#!/usr/bin/env python3
"""Release claims on task issues that went stale.

A claim lapses 6 hours after it was made unless an open pull request by the
claimant mentions the issue, and 48 hours after the last update of that pull
request. Needs `gh` authenticated with permission to write issues.
"""
import datetime as dt
import json
import os
import subprocess

REPO = os.environ.get("GITHUB_REPOSITORY", "adamtopaz/section-conjecture")
CLAIM_HOURS, PR_HOURS = 6, 48


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def ts(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


now = dt.datetime.now(dt.timezone.utc)
issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "claimed", "--state", "open",
                       "--limit", "1000", "--json", "number,assignees"))
for issue in issues:
    n = issue["number"]
    for login in [a["login"] for a in issue["assignees"]]:
        events = json.loads(gh("api", "--paginate", f"repos/{REPO}/issues/{n}/events"))
        claimed = [ts(e["created_at"]) for e in events
                   if e["event"] == "assigned" and e.get("assignee", {}).get("login") == login]
        since = max(claimed) if claimed else now
        prs = json.loads(gh("pr", "list", "--repo", REPO, "--state", "open", "--author", login,
                            "--search", f"#{n}", "--json", "number,updatedAt"))
        if prs:
            stale = all(now - ts(p["updatedAt"]) > dt.timedelta(hours=PR_HOURS) for p in prs)
            why = f"its pull request has had no activity for {PR_HOURS} hours"
        else:
            stale = now - since > dt.timedelta(hours=CLAIM_HOURS)
            why = f"no open pull request mentions #{n} within {CLAIM_HOURS} hours"
        if stale:
            gh("issue", "edit", str(n), "--repo", REPO, "--remove-assignee", login,
               "--remove-label", "claimed", "--add-label", "available")
            gh("issue", "comment", str(n), "--repo", REPO, "--body",
               f"Claim by {login} released automatically: {why}. Anyone may `/claim` it now.")
            print(f"released #{n} from {login}")
