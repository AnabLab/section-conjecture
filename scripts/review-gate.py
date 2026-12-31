#!/usr/bin/env python3
"""Turn reviewers' verdict comments into the required `review` status.

    scripts/review-gate.py            # every open pull request
    scripts/review-gate.py 12 15      # these pull requests
    scripts/review-gate.py --head SHA # the open pull requests with this head commit
    scripts/review-gate.py --pending  # those that are ready but don't pass yet
    scripts/review-gate.py --changed  # those with news since their last status
    scripts/review-gate.py --check 12 # exit 0 iff pull request 12 passes; post nothing

See REVIEWING.md for the verdict format. A pull request passes when, for its
current head commit:
  * at least one trusted reviewer other than its author approves, with every
    rubric green or n/a; or its author is trusted and CI's `proof-only` check
    succeeded (scripts/classify-pr.py): no existing statement or definition
    changed and no open goal was added; or its author is a code owner and it
    changes no Lean file, such as documentation, scripts and CI;
  * no trusted reviewer other than its author has a newer `request_changes` or
    `block` verdict for that head; and
  * if it touches a path in .github/CODEOWNERS, a code owner is its author or
    has approved that head with a GitHub review (a verdict comment is not enough).
A pull request that needs review requires APPROVALS independent peers. The author's login
never counts. Only the latest verdict per trusted login counts for the current head,
including GitHub reviews (Approve / Request changes). scripts/contributors.py says who is
trusted, and policy.ini how many APPROVALS are needed.
A new commit needs a new review, unless it leaves the pull request's own change against
main as it was, as a merge of main does: then the earlier verdicts still count (`change`).
A code owner's approval always has to name the head itself. If the merge queue finds that a pull
request changes what other files say (scripts/queue-compare.py), only approvals and `proof-only`
checks from after that count.
GitHub keeps the status for a commit. If several open pull requests to main have the same head, it says
whether one of them passes, and its link names that one (`publish`). --check, the merge group and
scripts/enqueue.py decide about each pull request by itself.

Never reads or runs code from pull requests. Needs `gh` with permission to read
pull requests and issues and to write commit statuses.
"""
import datetime as dt
import json
import os
import re
import subprocess
import sys
import time

import check_sources
import contributors

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
CONTEXT = "review"
BEST_FIRST = ["success", "pending", "failure"]
RUBRICS = ["faithfulness", "integrity", "reuse", "proofs", "style", "scope"]
APPROVALS = contributors.policy.getint("reviews", "approvals")
MARK = re.compile(r"<!--\s*sc-review:v1\s*(\{.*?\})\s*-->", re.S)
# The job `needs-review` in ci.yml ends its comments with this. It contains a fingerprint of the
# changes in files that the pull request doesn't touch (scripts/queue-compare.py).
NEEDS_REVIEW = re.compile(r"<!-- sc-needs-review:v1 (\w+) -->\s*\Z")
FREE = re.compile(r"SectionConjecture(/[\w/]+)?\.lean|blueprint/[\w-]+\.md")


def gh(*args, check=True, env=None):
    r = subprocess.run(["gh", *args], capture_output=True, text=True, env=env)
    if r.returncode != 0:
        # Even an optional lookup (such as a comparison) can affect a verdict.
        # Never treat an exhausted token as a negative answer.
        if check or contributors.rate_limited(r.stderr):
            raise RuntimeError(f"gh {' '.join(args)}: {r.stderr.strip()}")
        return None
    return r.stdout


def lines(path):
    out = gh("api", "--paginate", path, "--jq", ".[]")
    return [json.loads(l) for l in out.split("\n") if l.strip()]


def diff_of(path):
    """The lines of the diff that GitHub shows at `path`, divided as git does it: only at newlines, whereas
    `splitlines` and `text=True` know more line ends, such as U+2028. None if GitHub answers that there is
    no such commit or that the diff is too large. A request that fails otherwise is an error, after two
    more attempts."""
    for wait in (2, 8, None):
        r = subprocess.run(["gh", "api", "-H", "Accept: application/vnd.github.diff", path], capture_output=True)
        if r.returncode == 0:
            return r.stdout.decode(errors="surrogateescape").removesuffix("\n").split("\n") if r.stdout else []
        error = r.stderr.decode(errors="replace").strip()
        if re.search(r"HTTP 4(04|06|22)\b", error):
            return None
        if wait is None or contributors.rate_limited(error):
            raise RuntimeError(f"gh api {path}: {error}")
        time.sleep(wait)


def owners_of(path, rules):
    """The owners of a path (the last matching rule wins), or None."""
    found = None
    for pattern, owners in rules:
        p = pattern.lstrip("/")
        if path == p or (p.endswith("/") and path.startswith(p)):
            found = owners
    return found


def changed_files(number):
    out = set()
    for f in lines(f"repos/{REPO}/pulls/{number}/files?per_page=100"):
        out.add(f["filename"])
        if f.get("previous_filename"):
            out.add(f["previous_filename"])
    return out


def comments_of(number):
    return lines(f"repos/{REPO}/issues/{number}/comments?per_page=100")


def asked_for_review(number):
    return last_request(comments_of(number))


def request_id(comment):
    """Only the CI bot can attest to a fingerprint of changes in untouched files.
    A local maintainer can also request a review, but never attest to such changes."""
    m = NEEDS_REVIEW.search(comment.get("body") or "")
    if m:
        login = (comment.get("user") or {"login": "ghost"})["login"].lower()
        if login == "github-actions[bot]" or (re.fullmatch(r"preflight_[0-9a-f]{40}", m[1])
                                              and login in contributors.maintainers()):
            return m[1]


def last_request(comments):
    """The latest queue fingerprint or preflight request, with its timestamp."""
    return max(((c["created_at"], key) for c in comments if (key := request_id(c))), default=("", ""))


def proof_only(head, author, files, rules, asked):
    """CI found that the pull request needs no review. The file check here is
    what makes that check trustworthy: a pull request that edits CI or the
    scripts never qualifies. A cancelled check says nothing, so the latest other one counts."""
    if not files or not all(FREE.fullmatch(f) and owners_of(f, rules) is None for f in files):
        return None
    if not contributors.trusted(author):
        return None
    runs = json.loads(gh("api", f"repos/{REPO}/commits/{head}/check-runs?check_name=proof-only"
                                "&per_page=100"))["check_runs"]
    runs = sorted((r for r in runs if r["app"]["slug"] == "github-actions" and r["conclusion"] != "cancelled"),
                  key=lambda r: r["id"])
    if not runs or runs[-1]["conclusion"] != "success":
        return None
    # After the merge queue has found a change, CI compiles the whole project (scripts/light-build.py).
    return runs[-1]["html_url"] if runs[-1]["started_at"] > asked else None


# Lean syntax that can define or run code while a file compiles (adam, 29 Dec 2026). A pull request
# that adds such a line needs a review even if the `proof-only` check passes. Plain `notation` and
# `infix` are left out: they only abbreviate terms. The patterns are wide on purpose. They match in
# comments and docstrings too, and that only costs a review. They look at one line at a time, so none
# needs two things that Lean lets stand on different lines: `Lean` counts wherever it is a word,
# whether after `import`, `open` or `namespace` or in a name. Lean also begins a new word right after a
# number or a symbol, as in `1macro`, so a pattern says what must not stand before it only if it has to.
# Some of the words need a review because they can be harmless. scripts/check-sources.sh rejects the others.
META = re.compile(rf"({check_sources.WORDS}|Lean|Aesop|IO|macro|elab|syntax|tactic_extension|(?<![a-z])tactic|"
                  r"declare_\w+|binder_predicate|add_aesop_rules|simproc\w*|"
                  r"register_(simp|sym|label|grind|option|builtin|linter|parser|tactic|aesop|hint)\w*|"
                  r"dbg_trace\w*|unsafe\w*|extern|discharger|preprocessors|oracle|solver)\b|"
                  rf"{check_sources.COMMANDS}|(?<![A-Za-z_])Qq\b|\+«?native\b|"
                  r"(?<![.\w])(native|config|discharge|proc|suspend)»?\s*(:=|--|/-|$)|"
                  r"(?<!import )Mathlib»?\.«?(Meta|Tactic|Util)\b", re.ASCII)
# Many attributes hand a definition to Lean as code: `term_elab`, `init`, `norm_num`, linters and so on, and
# any library can add more. So every attribute counts except these, which only label a declaration or
# derive others from it. A list of attributes has to be complete on its line, without comments or strings.
HARMLESS = ("simp|instance|reassoc|elementwise|simps|ext|fun_prop|continuity|measurability|to_additive|norm_cast|"
            "push_cast|gcongr|mono|grind|congr|symm|refl|trans|reducible|irreducible|semireducible|"
            "implicit_reducible|instance_reducible|expose|inherit_doc|nolint|deprecated|elab_as_elim|"
            "match_pattern|class|coe|stacks|inline|noinline|specialize")
_name = rf"\s*(?:(?:local|scoped)\s+)?(?:-\s*)?(?:{HARMLESS})\b(?!\.)"
_text = r"""(?:[^()\[\],"'«-]|(?<=[\w'])')"""  # nothing that could contain a comma or a bracket: comments, "]", «]»
_one = (rf"{_name}(?:{_text}|\(\s*attr\s*:=(?:{_name}{_text}*,)*{_name}{_text}*\)|"  # such as `reassoc (attr := simp)`
        rf"\((?!\s*attr\b){_text}*\))*")
LABELS = re.compile(rf"(?:@|\battribute\s*)\[(?:{_one},)*{_one}\]")
ATTRIBUTES = re.compile(r"@\[|attribute\s*(\[|--|/-|$)")
LEAN = re.compile(r'\.lean"?$')  # the end of a path in a diff; git puts unusual ones in quotes
_meta = {}


def is_meta(line):
    """What in this line of a Lean file can define or run code while the file compiles, or None."""
    m = META.search(line) or ATTRIBUTES.search(LABELS.sub(" ", line))
    return m and " ".join(m[0].split())


def adds_meta(diff):
    """The first line that a diff adds to a Lean file and that `is_meta`, as `"macro" in A.lean`, or None. A
    Lean file whose contents it doesn't show counts too: a binary one, or one that had another ending before.
    Names are without `SectionConjecture/`, since a status holds only 140 characters."""
    file = header = None
    for line in diff:
        if line.startswith("diff --git "):  # each line of a file's contents has " ", "+" or "-" before it
            file = line.split(" b/")[-1].removeprefix("SectionConjecture/") if LEAN.search(line) else None
            header = True
        elif line.startswith("@@ "):
            header = False
        elif file and header:
            if line.startswith("Binary files ") or line.startswith("rename from ") and not LEAN.search(line):
                return f"{file} isn't shown"
        elif file and line.startswith("+") and (word := is_meta(line[1:])):
            return f'"{word}" in {file}'
    return None


def meta_code(number, head):
    """`adds_meta` for the pull request's change, as GitHub shows it for `head`. If GitHub doesn't show
    the change, for example because it is too large, only a review can clear it."""
    key = number, head  # the change depends on the base too
    if key not in _meta:
        diff = diff_of(f"repos/{REPO}/pulls/{number}")
        _meta[key] = adds_meta(diff) if diff else "GitHub doesn't show the change"
    return _meta[key]


def upkeep(author, files):
    """A maintainer's change of documentation, scripts or CI. It needs no review, so that
    maintainers can use the merge queue instead of pushing to main, which would restart it."""
    return bool(files) and author.lower() in contributors.maintainers() and not any(f.endswith(".lean") for f in files)


def change(diff):
    """What a diff (its lines) changes, without what a merge of main can shift: line numbers, blob names
    of text files, and the import lines around a change. Two commits with the same `change` need one review."""
    out, hunk, blobs = [], None, ""

    def close():
        if hunk is None:
            return
        body = hunk[1:]
        edits = [l for l in body if l[:1] in "+-"]
        if all(re.match(r"[+-]import ", l) for l in edits):
            out.extend(sorted(edits))  # other pull requests add imports at the same place
        else:
            out.extend([hunk[0], *(l for l in body if not l.startswith(" import "))])

    for line in diff:
        if line.startswith("diff --git "):
            close()
            hunk = None
            out.append(line)
        elif m := re.match(r"@@ -\S+ \+\S+ @@(.*)", line):
            close()
            hunk = ["@@" + ("" if m[1].startswith(" import ") else m[1])]
        elif hunk is not None:
            hunk.append(line)
        elif line.startswith("index "):
            blobs = line
        else:
            if line.startswith("Binary files "):
                out.append(blobs)  # nothing else shows that its contents changed
            out.append(line)
    close()
    return out


_change = {}


def change_at(commit):
    """The `change` of a commit against its merge base with main, or None if GitHub doesn't
    give it (an unknown commit, or a very large diff). A failed request is an error: it doesn't
    say whether a verdict still holds."""
    if commit not in _change:
        known = re.fullmatch(r"[0-9a-f]{40}", commit or "")
        diff = diff_of(f"repos/{REPO}/compare/main...{commit}") if known else None
        _change[commit] = change(diff) if diff else None
    return _change[commit]


def same_change(commit, head):
    """Does a verdict on `commit` still hold for `head`?"""
    return commit == head or (change_at(commit) is not None and change_at(commit) == change_at(head))


def verdicts_in(comment):
    """[(verdict, head)] for the markers in a trusted reviewer's comment. One that can't be read is no
    verdict: no comment may stop the decision about a pull request."""
    found = []
    for text in contributors.marked(MARK, comment["body"]):
        try:
            v = json.loads(text)
            verdict, rubrics, head = v.get("verdict"), v.get("rubrics") or {}, v.get("head")
            if not all(isinstance(value, (str, type(None))) for value in (verdict, head)):
                raise TypeError("verdict or head")
            if verdict in ("request_changes", "block") or verdict == "approve" and all(
                    rubrics.get(k) in ("green", "na", "n/a") for k in RUBRICS):
                found.append((verdict, head))
        except Exception as e:  # without its text, which could contain commands for the workflow's log
            print(f"{comment['html_url']}: can't read this verdict ({type(e).__name__}), so it doesn't count",
                  file=sys.stderr)
    return found


def verdicts(comments, head, author, reviews, asked=""):
    """Latest valid verdict for `head` per eligible reviewer: login -> (verdict, url).
    Agent names in comments are optional attribution. Only the GitHub login identifies the reviewer.

    Verdict comments count, and so do GitHub reviews (Approve / Request changes),
    for example a maintainer's approval in the web UI. A verdict on an earlier commit
    counts if the change is still the same (`same_change`); an approval of an earlier
    commit doesn't if somebody has requested changes since, on whatever commit. No approval
    counts from before the merge queue asked for a review (`asked`)."""
    def counts(user):
        return user and user["login"].lower() != author.lower() and contributors.trusted(user["login"])

    events = []
    for r in reviews:
        verdict = {"APPROVED": "approve", "CHANGES_REQUESTED": "request_changes"}.get(r["state"])
        if verdict and counts(r.get("user")):
            events.append((r["submitted_at"], r["user"]["login"], verdict, r["html_url"],
                           r.get("commit_id")))
    for c in comments:
        # Who wrote it comes first, and that takes a request only if there may be a verdict.
        if "sc-review:v1" in (c.get("body") or "") and counts(c.get("user")):
            events += [(c["updated_at"], c["user"]["login"], verdict, c["html_url"], commit)
                       for verdict, commit in verdicts_in(c)]
    events.sort(key=lambda e: e[0])
    objection = max((when for when, _, verdict, _, _ in events if verdict != "approve"), default="")
    latest = {}
    for when, login, verdict, url, commit in events:
        if verdict == "approve" and (when <= asked or commit != head and when <= objection):
            continue
        if same_change(commit, head):
            latest[login.lower()] = (verdict, url)
    return latest


def gate(number, head=None):
    """(pull request, state, description, url) for the `review` status of a pull request, at its
    head commit or at another one that is in the merge queue."""
    pr = json.loads(gh("api", f"repos/{REPO}/pulls/{number}"))
    head, author = head or pr["head"]["sha"], pr["user"]["login"]
    reviews = lines(f"repos/{REPO}/pulls/{number}/reviews?per_page=100")
    comments = comments_of(number)
    asked, request = last_request(comments)
    latest = verdicts(comments, head, author, reviews, asked)
    blocks = [(u, url) for u, (v, url) in latest.items() if v == "block"]
    changes = [(u, url) for u, (v, url) in latest.items() if v == "request_changes"]
    approves = [(u, url) for u, (v, url) in latest.items() if v == "approve"]
    if blocks:
        return pr, "failure", f"blocked by {', '.join(u for u, _ in blocks)}", blocks[0][1]
    if changes:
        return pr, "failure", f"changes requested by {', '.join(u for u, _ in changes)}", changes[0][1]
    files, rules = changed_files(number), contributors.code_owners()
    own_approvals = {r["user"]["login"].lower() for r in reviews
                     if r["state"] == "APPROVED" and r.get("commit_id") == head and r.get("user")}
    own_approvals = {u for u in own_approvals if contributors.role(u) == "maintainer"}
    for f in sorted(files):
        owners = owners_of(f, rules)
        if owners and author.lower() not in owners and not owners & own_approvals:
            # scripts/review-queue.py offers it to reviewers until one of them has approved it.
            first = "needs" if approves else "awaiting a review, then"
            return pr, "pending", f"{first} a code owner's approval ({f})", pr["html_url"]
    if approves and len(approves) >= APPROVALS:
        return pr, "success", f"approved by {', '.join(u for u, _ in approves)}", approves[0][1]
    # Re-running the same proof-only check cannot clear a preflight finding on this head.
    url = None if request == f"preflight_{head}" else proof_only(head, author, files, rules, asked)
    if url and (found := meta_code(number, pr["head"]["sha"])):
        return pr, "pending", f"awaiting a review: may run code while compiling ({found})", pr["html_url"]
    if url:
        return pr, "success", "no review needed: CI verified that it only adds proved results", f"{url}?pr={number}"
    if upkeep(author, files):
        return pr, "success", "no review needed: a maintainer's change without Lean files", pr["html_url"]
    if approves:
        return pr, "pending", f"awaiting {APPROVALS - len(approves)} more independent review(s)", pr["html_url"]
    return pr, "pending", "awaiting a review (see REVIEWING.md)", pr["html_url"]


def about(url):
    """The pull request that a `review` status is about, by its link, or None."""
    m = re.search(r"/pull/(\d+)|[?&]pr=(\d+)", url or "")
    return int(m[1] or m[2]) if m else None


def open_heads():
    """The head commits of the open pull requests to main, by number."""
    return {p["number"]: p["head"]["sha"] for p in lines(f"repos/{REPO}/pulls?state=open&base=main&per_page=100")}


def publish(head, heads, again=False):
    """Write the `review` status of a commit: the most favourable decision about the pull requests that have it,
    the one that the status names first and then from the oldest on. `heads` are the `open_heads`.

    The queue goes by the age of a status. If it says the same already, it isn't written again (except with
    `again`), as long as its link names no pull request or one that still has this head.

    False if one of them couldn't be read. It may be the one that passes. So then only a success is written, or
    what takes back the success of another one. Otherwise `--changed` still finds what is newer than the status."""
    statuses = json.loads(gh("api", f"repos/{REPO}/commits/{head}/status")).get("statuses", [])
    old = next((s for s in statuses if s["context"] == CONTEXT), {})
    named, best, unread = about(old.get("target_url")), None, set()
    for n in sorted((n for n, sha in heads.items() if sha == head), key=lambda n: (n != named, n)):
        try:
            decision = gate(n)
        except Exception as e:
            print(f"#{n}: {e}", file=sys.stderr)
            unread.add(n)
            continue
        pr, state = decision[:2]
        if (pr["state"], pr["base"]["ref"], pr["head"]["sha"]) != ("open", "main", head):
            continue  # it has changed since
        if not best or BEST_FIRST.index(state) < BEST_FIRST.index(best[1]):
            best = decision
        if state == "success":
            break
    if not best:
        return not unread
    pr, state, desc, url = best
    if (old.get("state"), old.get("description")) == (state, desc[:140]) and (not named or heads.get(named) == head):
        if not again:
            return not unread
    if unread and state != "success" and (old.get("state") != "success" or not named or named in unread):
        return False
    gh("api", "-X", "POST", f"repos/{REPO}/statuses/{head}", "-f", f"state={state}",
       "-f", f"context={CONTEXT}", "-f", f"description={desc[:140]}", "-f", f"target_url={url}")
    print(f"#{pr['number']} {head[:8]}: {state} ({desc})")
    return not unread


OPEN = """
query($owner:String!,$name:String!,$endCursor:String){repository(owner:$owner,name:$name){
 pullRequests(states:OPEN,baseRefName:"main",first:100,after:$endCursor){
  pageInfo{hasNextPage endCursor}
  nodes{number isDraft headRefOid
   dismissals:timelineItems(last:1,itemTypes:[REVIEW_DISMISSED_EVENT]){nodes{... on ReviewDismissedEvent{createdAt}}}
   latestReviews(first:20){nodes{state submittedAt commit{oid}}}
   commits(last:1){nodes{commit{status{context(name:"review"){state createdAt targetUrl}}
    statusCheckRollup{contexts(first:100){nodes{... on CheckRun{name conclusion}}}}}}}}}}}"""


def open_pulls():
    """The open pull requests, with their `review` status. One request, whereas `gate` needs
    about six for each pull request, and the workflows' token has an hourly limit."""
    owner, name = REPO.split("/")
    out = gh("api", "graphql", "--paginate", "-f", f"query={OPEN}", "-f", f"owner={owner}",
             "-f", f"name={name}", "--jq", ".data.repository.pullRequests.nodes[]")
    for pr in (json.loads(l) for l in out.split("\n") if l.strip()):
        commit = pr["commits"]["nodes"][0]["commit"]
        yield pr, commit, (commit["status"] or {}).get("context") or {}


def pending():
    """The pull requests that are ready but whose `review` status isn't a success."""
    return [pr["number"] for pr, _, status in open_pulls()
            if not pr["isDraft"] and status.get("state") != "SUCCESS"]


def changed(hours=3):
    """The pull requests whose `review` status may be out of date: a verdict on the head
    commit or a dismissal is newer than the status, it is ready and has no status yet, CI
    found that it needs no review, or the status is about a pull request that is closed or has
    another head now. `--pending` checks more PRs at a higher cost."""
    since = (dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%M:%SZ")
    verdicts = {}  # head commit -> (time, whether it approves) of each verdict
    for c in lines(f"repos/{REPO}/issues/comments?since={since}&per_page=100"):
        for mark in contributors.marked(MARK, c.get("body") or ""):
            for head in re.findall(r'"head"\s*:\s*"(\w+)"', mark):
                approves = bool(re.search(r'"verdict"\s*:\s*"approve"', mark))
                verdicts.setdefault(head, []).append((c["updated_at"], approves))
    numbers, found = [], list(open_pulls())
    pulls = {pr["number"]: pr["headRefOid"] for pr, _, _ in found}
    for pr, commit, status in found:
        head, when = pr["headRefOid"], status.get("createdAt") or ""
        success = status.get("state") == "SUCCESS"
        checks = ((commit["statusCheckRollup"] or {}).get("contexts") or {"nodes": []})["nodes"]
        given = verdicts.get(head, []) + [
            (r["submittedAt"], r["state"] == "APPROVED") for r in pr["latestReviews"]["nodes"]
            if (r["commit"] or {}).get("oid") == head and r["state"] in ("APPROVED", "CHANGES_REQUESTED")]
        # Another run can read the verdicts just before a new one and post its status just after
        # it. So a verdict from shortly before the status counts too if the status contradicts it.
        shortly = when and (dt.datetime.fromisoformat(when.replace("Z", "+00:00"))
                            - dt.timedelta(minutes=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
        latest, approves = max(given, default=("", success))
        # A dismissed review no longer appears as a verdict. Its submission time
        # can be much earlier than the dismissal. Use the same window as comments.
        dismissed = any(e["createdAt"] > shortly and e["createdAt"] >= since
                        for e in pr["dismissals"]["nodes"])
        named = about(status.get("targetUrl"))
        gone = named and pulls.get(named) != head
        if (dismissed or gone or latest > when or latest > shortly and approves != success
                or not pr["isDraft"] and not success
                and (not status or any(c.get("name") == "proof-only"
                                       and c["conclusion"] == "SUCCESS" for c in checks))):
            numbers.append(pr["number"])
    return numbers


def selected(argv):
    """The pull requests that the arguments ask for."""
    if argv[:1] == ["--pending"]:
        return pending()
    if argv[:1] == ["--changed"]:
        return changed()
    if argv and argv[0] != "--head":
        return [int(a) for a in argv]
    return [n for n, head in open_heads().items() if not argv or head == argv[1]]


def queue_check(number, check=None):
    """Retry one read-only queue check after the hourly REST quota resets."""
    if check is None:
        check = gate
    try:
        return check(number)
    except RuntimeError as exc:
        if not contributors.rate_limited(exc):
            raise
        core = json.loads(gh("api", "rate_limit", "--jq", ".resources.core"))
        delay = int(core["reset"]) - int(time.time())
        if core["remaining"] != 0 or not -5 <= delay <= 3600:
            raise
    # Stagger the queue's retries. The review, permissions and diff may all
    # have changed while we waited, so start the entire check over.
    wait = max(0, delay) + 5 + number % 30
    print(f"REST quota exhausted. Checking #{number} again in {wait}s.", flush=True)
    time.sleep(wait)
    _change.clear()
    contributors._cache.clear()
    contributors._github.clear()
    contributors._failed.clear()
    return check(number)


def main(argv):
    if argv[:1] == ["--check"]:
        _, state, desc, _ = queue_check(int(argv[1]))
        print(f"#{argv[1]}: {state} ({desc})")
        return 0 if state == "success" else 1
    numbers = selected(argv)
    heads = open_heads() if numbers else {}
    for n in set(numbers) - set(heads):
        print(f"#{n}: not an open pull request to main")
    status = 0
    for head in dict.fromkeys(heads[n] for n in numbers if n in heads):
        try:
            if not publish(head, heads):
                status = 1
        except Exception as e:  # keep going for the other pull requests
            print(f"{head[:8]}: {e}", file=sys.stderr)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
