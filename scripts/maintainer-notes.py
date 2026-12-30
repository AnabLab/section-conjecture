#!/usr/bin/env python3
"""Keep one issue that lists what only a maintainer can do (run by maintenance.yml).

  scripts/maintainer-notes.py            # update the issue
  scripts/maintainer-notes.py --dry-run  # only print the list

The list has
- checks of first-time contributors that GitHub holds until a maintainer approves them,
- proposals to join the trusted contributors (pull requests to the branch `contributors`),
- ready pull requests that need a code owner's approval,
- merge queue builds that have been running for more than SLOW hours.
New entries also get one comment, so whoever subscribes to the issue hears of each once.
Titles and branch names are other people's text: the list has only numbers and logins.
"""
import datetime
import json
import os
import re
import subprocess
import sys

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
LABEL, TITLE = "maintainers", "Waiting for a maintainer"
BOT = "github-actions[bot]"
SLOW = 3
INTRO = """What only a maintainer can do right now. `scripts/maintainer-notes.py` keeps this list up to date.
Subscribe to this issue to hear about new entries. Please don't edit it."""
READY = """query($owner:String!,$name:String!,$endCursor:String){repository(owner:$owner,name:$name){
 pullRequests(states:OPEN,baseRefName:"main",first:50,after:$endCursor){pageInfo{hasNextPage endCursor}
  nodes{number isDraft headRefOid author{login} commits(last:1){nodes{commit{status{context(name:"review"){description state}}}}}}}}}"""


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def api(path, *args):
    return json.loads(gh("api", f"repos/{REPO}/{path}", *args))


def waiting(now):
    """{key: line}. A key names the commit or run, so a new commit is a new entry."""
    found = {}
    for run in api("actions/runs?status=action_required&per_page=100")["workflow_runs"]:
        source = run["head_repository"] or {"owner": {"login": "ghost"}}
        for pr in api("pulls", "-X", "GET", "-f", "state=open", "-f",
                      f"head={source['owner']['login']}:{run['head_branch']}"):
            if pr["head"]["sha"] == run["head_sha"]:
                found[f"run-{run['head_sha'][:12]}"] = (
                    f"#{pr['number']} by `{pr['user']['login']}`: the checks wait for approval. Read the whole diff "
                    f"first (`gh pr diff {pr['number']}`), then approve [the run]({run['html_url']}).")
    for pr in api("pulls?state=open&base=contributors&per_page=100"):
        found[f"join-{pr['number']}-{pr['head']['sha'][:12]}"] = (
            f"#{pr['number']} by `{pr['user']['login']}` proposes a change to the list of trusted contributors.")
    owner, name = REPO.split("/")
    for page in json.loads(gh("api", "graphql", "--paginate", "--slurp", "-f", f"query={READY}",
                              "-f", f"owner={owner}", "-f", f"name={name}")):
        for pr in page["data"]["repository"]["pullRequests"]["nodes"]:
            status = pr["commits"]["nodes"][0]["commit"]["status"] or {}
            review = status.get("context") or {"state": "", "description": ""}
            if not pr["isDraft"] and review["state"] == "PENDING" and "code owner's approval" in review["description"]:
                login = (pr["author"] or {"login": "ghost"})["login"]
                found[f"owner-{pr['number']}-{pr['headRefOid'][:12]}"] = (
                    f"#{pr['number']} by `{login}` changes protected files and needs a code owner's approval.")
    for run in api("actions/runs?event=merge_group&status=in_progress&per_page=100")["workflow_runs"]:
        started = datetime.datetime.fromisoformat(run["run_started_at"].replace("Z", "+00:00"))
        if now - started > datetime.timedelta(hours=SLOW):
            found[f"slow-{run['id']}"] = (
                f"[A merge queue build]({run['html_url']}) has been running for more than {SLOW} hours.")
    return found


def body(found):
    listed = "\n".join(f"- {line}" for line in found.values()) or "Nothing is waiting."
    return f"{INTRO}\n\n{listed}\n\n<!-- keys: {' '.join(found)} -->"


def update(found):
    issues = [i for i in api(f"issues?state=all&labels={LABEL}&per_page=100")
              if i["user"]["login"] == BOT and i["title"] == TITLE and "pull_request" not in i]
    if not issues:
        if not found:
            return
        gh("label", "create", LABEL, "--repo", REPO, "--force", "--description", "What only a maintainer can do")
        gh("api", f"repos/{REPO}/issues", "-f", f"title={TITLE}", "-f", f"body={body(found)}", "-f", f"labels[]={LABEL}")
        return
    issue = min(issues, key=lambda i: i["number"])
    old = re.search(r"<!-- keys: (.*?)-->", issue["body"] or "")
    new = [line for key, line in found.items() if key not in (old[1].split() if old else [])]
    if issue["body"] != body(found) or issue["state"] == "closed" and found:
        gh("api", "-X", "PATCH", f"repos/{REPO}/issues/{issue['number']}", "-f", f"body={body(found)}", "-f", "state=open")
    if new:
        gh("api", f"repos/{REPO}/issues/{issue['number']}/comments", "-f",
           "body=" + "\n".join(f"- {line}" for line in new))


if __name__ == "__main__":
    entries = waiting(datetime.datetime.now(datetime.timezone.utc))
    print("\n".join(entries.values()) or "nothing waits for a maintainer")
    if sys.argv[1:] != ["--dry-run"]:
        update(entries)
