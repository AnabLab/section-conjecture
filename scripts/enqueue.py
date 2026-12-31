#!/usr/bin/env python3
"""Put pull requests that are ready to merge into the merge queue.

    scripts/enqueue.py             # every ready pull request
    scripts/enqueue.py --dry-run   # only say what would happen
    scripts/enqueue.py --retry 12  # also after it was removed from the queue

Ready means: open, not a draft, by a trusted author, `build` and `review`
succeeded and GitHub reports no conflict. A pull request that the queue already
removed at its current head commit is skipped, because its merged state failed
CI; push a fix, or use --retry if the failure was not its fault.

If a reviewer asks for changes while the pull request is in the queue, this script takes
it out. After a new approval it goes back in.

Several pull requests can have the same head commit, and GitHub keeps its statuses only once.
Then this script decides about the review of each of them by itself (`own_reviews`), until one that
is ready passes. The others wait for that one.

If a pull request fails its test in the queue, everything behind it is tested together with it
and fails too, but GitHub takes it out only when it has reached the front, up to an hour later.
This script takes it out after a compiler error if the preceding test has passed or the
failing file and its imports isolate the change to this entry. It says so in a comment.

The merge queue is first in, first out, and tests a few entries at a time. So only
QUEUE_LENGTH entries go there at once. The others wait here, where what matters
more can go first: phase 1 (an issue with the label `priority`) and upkeep go
before phase 2. The log bound is the project's priority, so its pull requests
and upkeep go first alongside those ready for more than three hours.
Within each group the oldest ready pull request goes first. After PATIENCE
hours, phase 2 counts as much as phase 1. A pull request also waits

- while another one that is ready or queued contains all its commits: a stack
  needs one test run instead of one for each part. When the other one has landed,
  this script closes the one that waited and the issues that it closes;
- while it contains one that is still in the queue: GitHub refuses it with the reason
  "invalid_merge_commit" until that one has landed;
- after such a refusal, while it shares commits outside main with one ahead of it.
  Two branches can build on the same unmerged work without either containing the other.
  After three refusals since the last successful build, allow an hour between attempts;
- while it contains one that failed in the queue and hasn't been fixed;
- while it conflicts with one that is ahead of it: the queue would only remove it,
  and test everything behind it again;
- while a proof-only result no longer covers the declarations it changes. A file can be
  new at the time of CI but already present by the time the pull request reaches the queue;
- while it has more than one merge base with main. That happens if a branch merges main and
  then a pull request that it contains lands. GitHub then sees conflicts that aren't there, or
  leaves a changed theorem in the file twice. This script asks the author to merge main again.

Auto-merge turned on by a workflow does not put a pull request into the queue,
hence this script. It fetches the commits of pull requests to compare them, but
never runs code from them.
"""
import collections
import datetime
import functools
import importlib.util
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


gate = load("review-gate")
classify = load("classify-pr")

QUEUE_LENGTH = 34  # GitHub tests up to 35 at once
PATIENCE = 6  # hours
LOGBOUND_PATIENCE = 3  # hours
SAME_COMMIT = 10  # so many ready pull requests with the same commit get a decision in each run

QUERY = """
query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){
 pullRequests(states:OPEN,baseRefName:"main",first:50,after:$cursor){pageInfo{hasNextPage endCursor} nodes{
  id number title body isDraft mergeStateStatus headRefOid author{login __typename}
  mergeQueueEntry{position state baseCommit{oid} headCommit{oid statusCheckRollup{state}}}
  closingIssuesReferences(first:20){nodes{number}}
  commits(last:1){nodes{commit{status{context(name:"review"){context state createdAt description targetUrl}}
   statusCheckRollup{contexts(first:100){nodes{... on CheckRun{name conclusion completedAt detailsUrl}}}}}}}
  timelineItems(last:3,itemTypes:[REMOVED_FROM_MERGE_QUEUE_EVENT]){
   pageInfo{hasPreviousPage startCursor}
   nodes{... on RemovedFromMergeQueueEvent{createdAt reason}}}
 }}}}"""
OLDER = """
query($id:ID!,$cursor:String!){node(id:$id){... on PullRequest{
 headRefOid
 timelineItems(last:30,before:$cursor,itemTypes:[REMOVED_FROM_MERGE_QUEUE_EVENT]){
  pageInfo{hasPreviousPage startCursor}
  nodes{... on RemovedFromMergeQueueEvent{createdAt reason}}}
}}}"""
MUTATION = """
mutation($id:ID!,$head:GitObjectID!){enqueuePullRequest(input:{pullRequestId:$id,expectedHeadOid:$head}){
 mergeQueueEntry{position}}}"""

DEQUEUE = "mutation($id:ID!){dequeuePullRequest(input:{id:$id}){clientMutationId}}"


def pulls():
    owner, name = gate.REPO.split("/")
    cursor = None
    while True:
        args = ["-f", f"query={QUERY}", "-f", f"owner={owner}", "-f", f"name={name}"]
        if cursor:
            args += ["-f", f"cursor={cursor}"]
        page = json.loads(gate.gh("api", "graphql", *args))["data"]["repository"]["pullRequests"]
        for pr in page["nodes"]:
            # Asked for by its name: GitHub lists the statuses last, and a commit can have more checks than one page.
            commit = pr["commits"]["nodes"][0]["commit"]
            if review := (commit["status"] or {}).get("context"):
                checks(pr).append(review)
            yield pr
        if not page["pageInfo"]["hasNextPage"]:
            return
        cursor = page["pageInfo"]["endCursor"]


def checks(pr):
    """The checks of its head commit and the `review` status."""
    commit = pr["commits"]["nodes"][0]["commit"]
    commit["statusCheckRollup"] = commit["statusCheckRollup"] or {"contexts": {"nodes": []}}
    return commit["statusCheckRollup"]["contexts"]["nodes"]


def rejected(pr):
    """A reviewer has asked for changes, and no approval has settled that."""
    return any(c.get("context") == "review" and c["state"] == "FAILURE" for c in checks(pr))


def compile_error(log):
    """A located Lean error in the failing round, not a previous deferral or a runner failure."""
    last = log.rsplit("##[group]Run scripts/queue-build.sh", 1)
    if len(last) != 2:
        return None
    lines = [s.partition("Z ")[2] for s in last[1].splitlines()]
    if "##[error]Process completed with exit code 1." not in lines:
        return None
    if not any(s in (">> compilation failed", "error: build failed") for s in lines):
        return None
    for line in lines:
        if m := re.match(r"error: (SectionConjecture/[\w/]+\.lean):\d+:\d+: (.*)", line):
            if re.search(r"timeout|timed out|out of memory|resource exhausted|no space left", m[2], re.I):
                return None
            return m[1]


def failed_file(head):
    path = f"repos/{gate.REPO}/actions"
    runs = json.loads(gate.gh("api", f"{path}/workflows/ci.yml/runs?event=merge_group&head_sha={head}"))
    run = next(iter(runs["workflow_runs"]), None)
    if not run or run["head_sha"] != head or run["conclusion"] != "failure":
        return None
    jobs = json.loads(gate.gh("api", f"{path}/runs/{run['id']}/jobs"))["jobs"]
    for job in jobs:
        if job["name"] != "build" or job["conclusion"] != "failure" or job["head_sha"] != head:
            continue
        if any(s["name"] == "Build, one round" and s["conclusion"] == "failure" for s in job["steps"]):
            # Logs contain ANSI colour sequences. Capture them, never relay them to the terminal.
            url = f"{path}/jobs/{job['id']}/logs"
            try:
                log = gate.gh("api", url)
            except RuntimeError as e:
                if "--allow-escape-sequences" not in str(e):
                    raise
                log = gate.gh("api", "--allow-escape-sequences", url)
            return compile_error(log)


def attributable(folder, start, base, head, tip, file):
    """Check the actual merge group, not the PR diff against today's main.
    Walk the imports at the failing head, including new files and imports.
    This entry must change something in that closure and no unverified
    predecessor may have changed anything in it.
    Read source as data only. Never check out or execute queue code."""
    def git(*args):
        return subprocess.run(["git", "-C", folder, *args], check=True, timeout=60, capture_output=True).stdout

    if git("show", "-s", "--format=%P", head).decode().split() != [base, tip]:
        return False

    def changed(a, b):
        return set(git("diff", "--no-renames", "--name-only", "-z", a, b).decode().split("\0")[:-1])

    ahead, own = changed(start, base), changed(base, head)
    if any(not re.fullmatch(r"SectionConjecture/[\w/]+\.lean|blueprint/[\w-]+\.md", p) for p in ahead | own):
        return False
    spec = importlib.util.spec_from_file_location("extra_cache", os.path.join(HERE, "extra-cache.py"))
    extra = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(extra)
    seen, todo = set(), [file]
    # The archive is read in memory, including when the script runs outside a checkout.
    with zipfile.ZipFile(io.BytesIO(git("archive", "--format=zip", "-0", head, "SectionConjecture"))) as src:
        while todo:
            path = todo.pop()
            if path in seen:
                continue
            if path in ahead:
                return False
            seen.add(path)
            todo.extend(m.replace(".", "/") + ".lean" for m in extra.imports(src.read(path).decode())
                        if m.startswith("SectionConjecture."))
    return bool(own & seen)


def first_failure(prs):
    """Only a contiguous queue prefix can identify the entry that introduced an error."""
    ahead = start = None
    queued = sorted((p for p in prs if p["mergeQueueEntry"]), key=lambda p: p["mergeQueueEntry"]["position"])
    for pos, pr in enumerate(queued, 1):
        entry = pr["mergeQueueEntry"]
        base = (entry.get("baseCommit") or {}).get("oid")
        head = entry.get("headCommit") or {}
        if entry["position"] != pos or not base or not head.get("oid") or (ahead and base != ahead):
            return None
        failed = (head.get("statusCheckRollup") or {}).get("state") == "FAILURE"
        if failed or entry.get("state") == "UNMERGEABLE":
            if ahead and failed and entry.get("state") == "UNMERGEABLE":
                return pr, start, base, head["oid"]
            return None
        if entry["state"] == "MERGEABLE":
            start = head["oid"]
        elif not start:
            start = base
        ahead = head["oid"]


def culprit(prs):
    candidate = first_failure(prs)
    if not candidate:
        return None
    pr, start, base, head = candidate
    try:
        file = failed_file(head)
        if not file:
            return None
        if start != base:
            with tempfile.TemporaryDirectory() as folder:
                subprocess.run(["git", "init", "--bare", "-q", folder], check=True)
                subprocess.run(["git", "-C", folder, "fetch", "--quiet", "--no-tags", "--depth=2",
                                f"https://github.com/{gate.REPO}.git", head, start], check=True, timeout=90)
                if not attributable(folder, start, base, head, pr["headRefOid"], file):
                    return None
        # Another removal or a new commit can invalidate the evidence while we collect it.
        fresh = first_failure(pulls())
        if fresh and fresh[1:] == candidate[1:] and fresh[0]["id"] == pr["id"]:
            if fresh[0]["headRefOid"] == pr["headRefOid"]:
                return pr
    except (RuntimeError, OSError, ValueError, KeyError, subprocess.SubprocessError, zipfile.BadZipFile) as e:
        print(f"#{pr['number']}: could not confirm queue failure ({type(e).__name__}), waiting")


def report_failure(pr):
    """Tell the author, with a link to the failed run."""
    path = f"repos/{gate.REPO}"
    head = pr["mergeQueueEntry"]["headCommit"]["oid"]
    run = gate.gh("api", f"{path}/actions/runs?head_sha={head}&event=merge_group&status=failure", "--jq",
                  ".workflow_runs[0].html_url // empty", check=False) or ""
    gate.gh("api", f"{path}/issues/{pr['number']}/comments", "-f",
            "body=I took this pull request out of the merge queue: merged with `main` and the pull requests ahead "
            f"of it, it fails CI{f' ([log]({run.strip()}))' if run.strip() else ''}, and everything behind it would "
            "fail too. Often another pull request has just added a declaration with the same name. Please merge "
            "`main`, fix it and push; then it is queued again automatically. If the failure has nothing to do with "
            "this pull request, a maintainer can queue it again.")


def last_build(pr):
    return max((c["completedAt"] for c in checks(pr)
                if c.get("name") == "build" and c["conclusion"] == "SUCCESS"), default="")


def removals(pr):
    """Removals before the latest successful build concern an older attempt.
    A manual removal counts until the review succeeds again."""
    approved = max((c["createdAt"] for c in checks(pr)
                    if c.get("context") == "review" and c["state"] == "SUCCESS"), default="")
    passed = last_build(pr)
    return [e for e in pr["timelineItems"]["nodes"]
            if e["createdAt"] > passed and (e.get("reason") != "manual" or e["createdAt"] > approved)]


def was_removed(pr):
    """Even repeated invalid_merge_commit refusals say nothing about CI."""
    return any(e.get("reason") != "invalid_merge_commit" for e in removals(pr))


def complete_history(pr):
    """A real failure may precede all three visible refusals. Look back only as far
    as needed. If a page is unavailable, stop before enqueueing anything."""
    page = pr["timelineItems"]
    seen = set()
    while page["pageInfo"]["hasPreviousPage"] and not was_removed(pr):
        if page["nodes"] and page["nodes"][0]["createdAt"] <= last_build(pr):
            break
        cursor = page["pageInfo"]["startCursor"]
        if not cursor or cursor in seen:
            raise RuntimeError(f"cannot read earlier removals for #{pr['number']}")
        seen.add(cursor)
        reply = json.loads(gate.gh("api", "graphql", "-f", f"query={OLDER}",
                                   "-f", f"id={pr['id']}", "-f", f"cursor={cursor}"))
        if reply.get("errors") or reply["data"]["node"]["headRefOid"] != pr["headRefOid"]:
            raise RuntimeError(f"cannot verify removal history for #{pr['number']}")
        page = reply["data"]["node"]["timelineItems"]
        pr["timelineItems"]["nodes"][:0] = page["nodes"]


def cooldown(pr, now):
    times = [e["createdAt"] for e in removals(pr) if e.get("reason") == "invalid_merge_commit"]
    return len(times) >= 3 and now - datetime.datetime.fromisoformat(
        max(times).replace("Z", "+00:00")) < datetime.timedelta(hours=1)


def author(pr):
    who = pr["author"] or {"login": "ghost", "__typename": "User"}
    return who["login"] + ("[bot]" if who["__typename"] == "Bot" else "")


def skip_reason(pr, retry=()):
    if pr["isDraft"]:
        return "draft"
    if pr["mergeQueueEntry"]:
        return f"already queued at position {pr['mergeQueueEntry']['position']}"
    if pr.get("behind"):
        return "others with the same commit go first"
    if rejected(pr):
        return "a reviewer asked for changes"
    # The merge state depends on the reader. Check both required results directly.
    if pr["mergeStateStatus"] not in ("CLEAN", "UNSTABLE"):
        return f"not ready ({pr['mergeStateStatus'].lower()})"
    # A cancelled run says nothing about the commit. GitHub also calls one cancelled that has reached its time limit.
    contexts = [c for c in checks(pr) if c.get("conclusion") != "CANCELLED"]
    for name, key, result in (("build", "name", "conclusion"), ("review", "context", "state")):
        states = [c.get(result) for c in contexts if c.get(key) == name]
        if not states or any(state != "SUCCESS" for state in states):
            return f"waiting for {name}"
    if was_removed(pr) and pr["number"] not in retry:
        return "the queue removed it at this commit; needs a fix or --retry"
    try:
        if not gate.contributors.trusted(author(pr)):
            return f"{author(pr)} is not a trusted contributor"
    except gate.contributors.Unanswered as e:  # only this author's pull requests wait
        return str(e)
    return None


def own_reviews(prs, retry=()):
    """The `review` status belongs to a commit, so it can be about another pull request that has or had the
    same head (gate.publish). If such a pull request is in the queue or seems ready, put the decision about
    itself in the place of that status. Queued ones go first, then those by trusted authors; among these the one
    that the status names, then the oldest. Once a ready or queued one passes, or SAME_COMMIT of them have been
    asked about, the other ready ones wait."""
    def review(pr):
        return next((c for c in checks(pr) if c.get("context") == "review"), {})

    def named(pr):
        return gate.about(review(pr).get("targetUrl"))

    def order(pr):  # `skip_reason` has already asked about the author
        queued = bool(pr["mergeQueueEntry"])
        unknown = not queued and gate.contributors.role(author(pr)) == "other"
        return not queued, unknown, named(pr) != pr["number"], pr["number"]

    heads, asked = collections.Counter(pr["headRefOid"] for pr in prs), collections.Counter()
    ready = [pr for pr in prs if review(pr) and (pr["mergeQueueEntry"] or not skip_reason(pr, retry))]
    for pr in sorted(ready, key=order):
        head = pr["headRefOid"]
        if heads[head] == 1 and named(pr) in (None, pr["number"]):
            continue
        if not pr["mergeQueueEntry"] and asked[head] >= SAME_COMMIT:
            pr["behind"] = True
            continue
        try:
            _, state, text, url = gate.gate(pr["number"])
        except Exception as e:  # keep going for the others
            state, text, url = "pending", f"can't decide about its review now ({e})", None
        print(f"#{pr['number']}: another pull request has or had the same commit; its own review: {state} ({text})")
        review(pr).update(state=state.upper(), description=text, targetUrl=url)
        pr["own_review"] = True
        asked[head] += SAME_COMMIT if state == "success" else 1


def issues(pr):
    """The issues that a pull request closes, or else the ones it mentions first."""
    closes = [i["number"] for i in pr["closingIssuesReferences"]["nodes"]]
    text = f"{pr['title']} {(pr['body'] or '')[:600]}"
    return closes or [int(n) for n in re.findall(r"#(\d+)", text)][:10]


def issue_labels(numbers):
    """{issue: its labels}, without the numbers that belong to pull requests."""
    owner, name = gate.REPO.split("/")
    found, numbers = {}, sorted(set(numbers))
    for i in range(0, len(numbers), 50):
        fields = " ".join(f"i{n}:issueOrPullRequest(number:{n}){{... on Issue{{labels(first:20){{nodes{{name}}}}}}}}"
                          for n in numbers[i:i + 50])
        query = f'{{repository(owner:"{owner}",name:"{name}"){{{fields}}}}}'
        try:
            reply = json.loads(gate.gh("api", "graphql", "-f", f"query={query}"))
        except RuntimeError as e:  # such as a number that is neither
            print(f"no labels for {numbers[i:i + 50]}: {e}", file=sys.stderr)
            continue
        for key, issue in reply["data"]["repository"].items():
            if issue and "labels" in issue:
                found[int(key[1:])] = {label["name"] for label in issue["labels"]["nodes"]}
    return found


def ready_since(pr):
    """When the last of `build` and `review` succeeded."""
    rollup = pr["commits"]["nodes"][0]["commit"]["statusCheckRollup"]
    times = [c.get("completedAt") or c.get("createdAt") for c in rollup["contexts"]["nodes"]
             if c.get("name") == "build" and c["conclusion"] == "SUCCESS"
             or c.get("context") == "review" and c["state"] == "SUCCESS"]
    return max(filter(None, times), default="")


def rank(pr, labels, now):
    """What goes first has the smaller rank."""
    since = ready_since(pr)
    known = [labels[n] for n in issues(pr) if n in labels]
    later = bool(known) and not any("priority" in names for names in known)
    behind_logbound = bool(known) and not any("area:logbound" in names for names in known)
    if since:
        waited = now - datetime.datetime.fromisoformat(since.replace("Z", "+00:00"))
        later = later and waited < datetime.timedelta(hours=PATIENCE)
        behind_logbound = behind_logbound and waited <= datetime.timedelta(hours=LOGBOUND_PATIENCE)
    return later, behind_logbound, since, pr["number"]


@functools.cache
def published():
    """One snapshot per invocation. Only use it for files unchanged in the replay."""
    with tempfile.TemporaryDirectory() as tmp:
        folder = os.path.join(tmp, "main")
        env = dict(os.environ, GITHUB_REPOSITORY=gate.REPO)
        env.setdefault("GITHUB_EVENT_NAME", "")
        subprocess.run([os.path.join(HERE, "main-state.sh"), folder], env=env, timeout=120, check=True)
        with open(os.path.join(folder, "main.sha")) as f:
            return f.read().strip(), classify.read_decls(os.path.join(folder, "decls.lock"))


def declarations(pr):
    """Read only decls.lock from the successful check for this head. Never extract a PR archive."""
    runs = {m[1] for c in checks(pr) if c.get("name") == "proof-only" and c["conclusion"] == "SUCCESS"
            and (m := re.fullmatch(r"https://github[.]com/" + re.escape(gate.REPO) + r"/actions/runs/(\d+)/job/\d+",
                                   c.get("detailsUrl") or ""))}
    if len(runs) != 1:
        raise ValueError("ambiguous proof-only run")
    path = f"repos/{gate.REPO}/actions"
    limit = 64 * 1024**2
    run = runs.pop()
    data = json.loads(gate.gh("api", f"{path}/runs/{run}/artifacts?name=check"))
    artifact, = [a for a in data["artifacts"] if a["name"] == "check" and not a["expired"]
                 and a["workflow_run"]["id"] == int(run) and a["workflow_run"]["head_sha"] == pr["headRefOid"]
                 and a["size_in_bytes"] <= limit]
    url = f"{path}/artifacts/{artifact['id']}/zip"
    raw = subprocess.run(["gh", "api", "--allow-escape-sequences", url], stdout=subprocess.PIPE,
                         timeout=30, check=True).stdout
    with zipfile.ZipFile(io.BytesIO(raw)) as archive, tempfile.TemporaryDirectory() as tmp:
        if archive.namelist().count("decls.lock") != 1 or archive.getinfo("decls.lock").file_size > limit:
            raise ValueError("bad declaration file")
        lock = os.path.join(tmp, "decls.lock")
        with open(lock, "wb") as f:
            f.write(archive.read("decls.lock"))
        return classify.read_decls(lock)


def request_review(pr, found):
    """One request per head. Refresh the required status even after a partial failure."""
    n, head = pr["number"], pr["headRefOid"]
    key = f"preflight_{head}"
    if not any(gate.request_id(c) == key for c in gate.comments_of(n)):
        changes = "\n".join(found[:50]).replace("~", "")[:9000]
        body = f"""**This pull request needs a review after all.** Before admission, the queue replay found
these changes to existing declarations in files touched by {head}:

~~~
{changes}
~~~

A file can have been new when CI tested the pull request and already be on main now.
Please explain the changes for a reviewer, or push a correction. Reviewers, please check
the list and post a verdict after this comment. The full build still checks other files.
<!-- sc-needs-review:v1 {key} -->"""
        gate.gh("api", f"repos/{gate.REPO}/issues/{n}/comments", "-f", f"body={body}")
    gate.publish(head, gate.open_heads())


def preflight(pr, replay, before, publish=False):
    """Hold a confirmed change. Missing evidence leaves the decision to the full build."""
    n, head = pr["number"], pr["headRefOid"]
    if replay.head(n) != head:
        return "head changed during replay"
    if any(c.get("context") == "review" and c["state"] == "SUCCESS"
           and (c.get("description") or "").startswith("approved by ") for c in checks(pr)):
        return None

    def changed(base, tip, *flags):
        return {f for f in replay.git("diff", "--name-only", "--no-renames", *flags, base, tip,
                                     "--", "SectionConjecture").stdout.splitlines() if f.endswith(".lean")}

    files = changed(before, replay.main, "--diff-filter=MDT")
    if not files:
        return None
    try:
        sha, old = published()
        uncertain = files & (changed(sha, before) | changed(head, replay.main))
        if uncertain:
            print(f"#{n}: leaving {len(uncertain)} files with combined edits or stale sources to the full build")
        modules = {classify.module(f) for f in files - uncertain}
        old = {k: v for k, v in old.items() if v[0] in modules}
        if not old:
            return None
        now = declarations(pr)
        missing = {v[0] for v in old.values()} - {v[0] for v in now.values()}
        if missing:
            print(f"#{n}: leaving {len(missing)} modules absent from the archive to the full build")
            old = {k: v for k, v in old.items() if v[0] not in missing}
        found = classify.reasons([], set(), old, now, set(), set(), [])
    except (RuntimeError, ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError, zipfile.BadZipFile) as e:
        print(f"#{n}: CI declarations unavailable ({type(e).__name__}); leaving comparison to the full build")
        return None
    if not found:
        return None
    # A verdict can arrive while the status still says proof-only.
    try:
        current, state, text, _ = gate.gate(n, head)
        if current["head"]["sha"] != head:
            return "head changed during preflight"
        if state == "success" and text.startswith("approved by "):
            return None
        if publish:
            request_review(pr, found)
    except RuntimeError:
        return f"could not confirm the review request for {found[0]}"
    return f"needs review on this base: {found[0]}"


class Replay:
    """The heads of pull requests in a scratch repository, and `main` after the
    queue has merged the ones given to `add`: squashed, or with a merge commit. After a
    merge commit, a pull request that contains the merged one doesn't conflict with it."""

    def __init__(self, folder, numbers, squash=False):
        self.folder, self.squash = folder, squash
        self.git("init", "-q", "--bare")
        self.git("fetch", "-q", "--no-tags", f"https://github.com/{gate.REPO}.git", "refs/heads/main:refs/heads/main",
                 *[f"+refs/pull/{n}/head:refs/pr/{n}" for n in numbers])
        self.main = self.git("rev-parse", "refs/heads/main").stdout.strip()

    def git(self, *args, ok=(0,)):
        names = {f"GIT_{who}_{what}": "replay" for who in ("AUTHOR", "COMMITTER") for what in ("NAME", "EMAIL")}
        done = subprocess.run(["git", "-C", self.folder, *args], capture_output=True, text=True,
                              env={**os.environ, **names})
        if done.returncode not in ok:
            raise RuntimeError(f"git {args[0]}: {done.stderr.strip()[-300:]}")
        return done

    def head(self, number):
        return self.git("rev-parse", f"refs/pr/{number}").stdout.strip()

    def contains(self, outer, inner):
        """Whether `outer` has all commits of `inner`. Of two equal ones, the older has them."""
        if self.head(outer) == self.head(inner):
            return outer < inner
        return self.git("merge-base", "--is-ancestor", f"refs/pr/{inner}", f"refs/pr/{outer}",
                        ok=(0, 1)).returncode == 0

    def bases(self, number, main=None):
        """How many merge bases the pull request has with `main`, as the queue will find it."""
        return len(self.git("merge-base", "--all", main or self.main, f"refs/pr/{number}",
                            ok=(0, 1)).stdout.split())

    def shares_unmerged(self, number, ahead):
        """Does this head share a commit outside main with any of the heads ahead?
        Git compares the first head to a hypothetical merge of all the others."""
        if not ahead:
            return False
        bases = self.git("merge-base", "--all", f"refs/pr/{number}",
                         *(f"refs/pr/{n}" for n in ahead), ok=(0, 1)).stdout.split()
        return any(self.git("merge-base", "--is-ancestor", base, "refs/heads/main",
                            ok=(0, 1)).returncode == 1 for base in bases)

    def landed(self, number):
        """Whether `main` has all changes of the pull request already."""
        merged = self.git("merge-tree", "--write-tree", "refs/heads/main", f"refs/pr/{number}", ok=(0, 1))
        return merged.stdout.split()[0] == self.git("rev-parse", "refs/heads/main^{tree}").stdout.strip()

    def add(self, number):
        """Merge the pull request into `main`. False if that conflicts."""
        merged = self.git("merge-tree", "--write-tree", self.main, f"refs/pr/{number}", ok=(0, 1))
        if merged.returncode:
            return False
        tree = merged.stdout.split()[0]
        parents = [self.main] if self.squash else [self.main, self.head(number)]
        self.main = self.git("commit-tree", tree, *[a for p in parents for a in ("-p", p)],
                             "-m", f"#{number}").stdout.strip()
        return True


def squashes():
    """Whether the merge queue squashes pull requests (a setting of the ruleset for `main`)."""
    return "SQUASH" in (gate.gh("api", f"repos/{gate.REPO}/rules/branches/main", "--jq",
                                '.[] | select(.type == "merge_queue").parameters.merge_method', check=False) or "")


SEVERAL_BASES = "waits: it has several merge bases with main; needs a merge of main"


def ask_for_merge(pr):
    """Ask the author once per head commit to merge main."""
    path = f"repos/{gate.REPO}/issues/{pr['number']}/comments"
    mark = f"<!-- sc-merge-main {pr['headRefOid']} -->"
    if any(mark in (c.get("body") or "") for c in gate.lines(f"{path}?per_page=100")):
        return
    gate.gh("api", path, "-f", "body=This pull request is ready, but GitHub can't merge it reliably: it merged `main`, "
            "and later a pull request that it contains landed. So it has several merge bases with `main`, and GitHub may "
            "report conflicts that aren't there or keep a changed theorem twice. Please merge `main` into the branch once "
            f"more (don't rebase) and push. If the review check then asks for a review again, ask your "
            f"reviewer to confirm the approval for the new commit. After that it is queued automatically.\n{mark}")


def plan(ready, queued, replay, room, broken=(), refused=(), cooling=(), screen=None):
    """(pull request, why it waits or None) for each of `ready`, which is sorted by
    rank. `queued` are the numbers in the queue, in order. `broken` failed there.
    GitHub refused to form a merge commit for `refused`."""
    for number in queued:
        replay.add(number)
    ahead = list(queued)
    # A top that cannot enter the queue must not hold back a clean lower branch.
    blocked = {}
    for pr in ready:
        n = pr["number"]
        if failed := next((m for m in broken if m != n and replay.contains(n, m)), None):
            blocked[n] = failed
    numbers = queued + [p["number"] for p in ready if p["number"] not in blocked and p["number"] not in cooling]
    for pr in ready:
        n = pr["number"]
        outer = next((m for m in numbers if m != n and replay.contains(m, n)), None)
        inner = next((m for m in queued if m != n and replay.contains(n, m)), None)
        if outer:
            yield pr, f"waits: #{outer} contains it"
        elif inner:
            yield pr, f"waits: it contains #{inner}, which has to land first"
        elif n in blocked:
            yield pr, f"waits: it contains #{blocked[n]}, which failed in the queue"
        elif room <= 0:
            yield pr, "waits: the queue is long enough"
        elif n in refused and replay.shares_unmerged(n, ahead):
            yield pr, "waits: shares unmerged commits with an entry ahead (invalid_merge_commit)"
        elif n in cooling:
            yield pr, "waits: less than an hour since repeated invalid_merge_commit refusals"
        elif replay.bases(n) > 1:
            yield pr, SEVERAL_BASES
        else:
            before = getattr(replay, "main", None)
            if not replay.add(n):
                yield pr, "waits: it conflicts with a pull request that is ahead of it in the queue"
                continue
            if screen and (reason := screen(pr, replay, before)):
                replay.main = before
                yield pr, f"waits: {reason}"
                continue
            room -= 1
            ahead.append(n)
            yield pr, None
            # A refused mutation never occupied a place in the real queue.
            if pr.get("refused"):
                replay.main = before
                room += 1
                ahead.remove(n)
                numbers.remove(n)


def close(pr):
    """Close a pull request that has nothing left to add, and the issues it closes."""
    n, path = pr["number"], f"repos/{gate.REPO}"
    gate.gh("api", f"{path}/issues/{n}/comments", "-f",
            "body=Everything in this pull request is on `main` now: another one that contained it was merged. Closing.")
    gate.gh("api", "-X", "PATCH", f"{path}/pulls/{n}", "-f", "state=closed")
    for issue in pr["closingIssuesReferences"]["nodes"]:
        gate.gh("api", "-X", "PATCH", f"{path}/issues/{issue['number']}", "-f", "state=closed")


def change_queue(pr, token, *, add):
    """Use the installation token only for this one queue mutation."""
    mutation = MUTATION if add else DEQUEUE
    args = ["api", "graphql", "-f", f"query={mutation}", "-f", f"id={pr['id']}"]
    if add:
        args.extend(["-f", f"head={pr['headRefOid']}"])
    if token:
        gate.gh(*args, env=dict(os.environ, GH_TOKEN=token))
    else:  # Local maintenance with the operator's existing gh login.
        gate.gh(*args)


def main(argv):
    unknown = [a for a in argv if a not in ("--dry-run", "--retry") and not (a.isdigit() and "--retry" in argv)]
    if unknown:
        raise SystemExit(f"unknown argument: {' '.join(unknown)}\n\n{__doc__.split('Ready means')[0].strip()}")
    # Other gh calls and subprocesses use only the normal job credential.
    token = os.environ.pop("QUEUE_TOKEN", None)
    if token == "":
        raise RuntimeError("Queue token was requested but not supplied")
    dry = "--dry-run" in argv
    retry = {int(a) for a in argv if a.isdigit()} if "--retry" in argv else set()
    failed = False
    prs = list(pulls())
    for _ in range(4):  # GitHub recomputes the state in the background
        if not any(p["mergeStateStatus"] == "UNKNOWN" and not p["isDraft"] and not p["mergeQueueEntry"]
                   for p in prs):
            break
        time.sleep(10)
        prs = list(pulls())
    own_reviews(prs, retry)
    for pr in prs:
        if pr["mergeQueueEntry"] and rejected(pr):
            what = "would take" if dry else "taking"
            print(f"#{pr['number']}: a reviewer asked for changes; {what} it out of the queue")
            try:
                dry or change_queue(pr, token, add=False)
                pr["mergeQueueEntry"] = None
                if pr.get("own_review") and not dry:
                    # The status may say something else, and `removals` goes by its age. So write it after this.
                    gate.publish(pr["headRefOid"], gate.open_heads(), again=True)
            except RuntimeError as e:
                failed = True
                print(f"#{pr['number']}: could not take it out of the queue: {e}", file=sys.stderr)
    pr = culprit(prs)
    if pr:
        print(f"#{pr['number']}: its test in the queue failed; {'would take' if dry else 'taking'} it out")
        try:
            if not dry:
                change_queue(pr, token, add=False)
                report_failure(pr)
        except RuntimeError as e:
            failed = True
            print(f"#{pr['number']}: could not take it out of the queue: {e}", file=sys.stderr)
        prs.remove(pr)
    for p in prs:
        if not p["mergeQueueEntry"]:
            complete_history(p)
    broken = [p["number"] for p in [*([pr] if pr else []), *prs]
              if p is pr or not p["mergeQueueEntry"] and p["number"] not in retry and was_removed(p)]
    ready = []
    for pr in sorted(prs, key=lambda p: p["number"]):
        why = skip_reason(pr, retry)
        if why:
            print(f"#{pr['number']}: {why}")
        else:
            ready.append(pr)
    if not ready:
        return 1 if failed else 0
    labels = issue_labels(n for pr in ready for n in issues(pr))
    now = datetime.datetime.now(datetime.timezone.utc)
    ready.sort(key=lambda pr: rank(pr, labels, now))
    queued = [pr["number"] for pr in sorted((p for p in prs if p["mergeQueueEntry"]),
                                            key=lambda p: p["mergeQueueEntry"]["position"])]
    with tempfile.TemporaryDirectory() as folder:
        replay = Replay(folder, queued + broken + [pr["number"] for pr in ready], squashes())
        for pr in [pr for pr in ready if replay.landed(pr["number"])]:
            ready.remove(pr)
            print(f"#{pr['number']}: main has all of it; {'would close' if dry else 'closing'} it")
            try:
                dry or close(pr)
            except RuntimeError as e:
                failed = True
                print(f"#{pr['number']}: could not close: {e}", file=sys.stderr)
        refused = {p["number"] for p in ready if any(e.get("reason") == "invalid_merge_commit" for e in removals(p))}
        cooling = {p["number"] for p in ready if cooldown(p, now)}
        screen = functools.partial(preflight, publish=not dry)
        for pr, why in plan(ready, queued, replay, QUEUE_LENGTH - len(queued), broken, refused, cooling, screen):
            if why or dry:
                print(f"#{pr['number']}: {why or 'would enqueue'}")
                try:  # If the other pull request is still in the queue, merging main doesn't help yet.
                    if why == SEVERAL_BASES and not dry and replay.bases(pr["number"], "refs/heads/main") > 1:
                        ask_for_merge(pr)
                except RuntimeError as e:
                    print(f"#{pr['number']}: could not ask for a merge: {e}", file=sys.stderr)
                continue
            try:
                change_queue(pr, token, add=True)
                print(f"#{pr['number']}: enqueued")
            except RuntimeError as e:
                failed = True
                pr["refused"] = True
                print(f"#{pr['number']}: could not enqueue: {e}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
