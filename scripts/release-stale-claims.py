#!/usr/bin/env python3
"""Release claims on task issues that went stale.

A claim lapses 6 hours after it was made unless an open pull request by the
claimant mentions the issue. A draft keeps it for 48 hours after its last
update, a pull request that is ready for 7 days (it may be waiting for others).
Needs `gh` authenticated with permission to write issues.
"""
import datetime as dt
import json
import os
import re
import subprocess

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
CLAIM_HOURS, DRAFT_HOURS, READY_HOURS = 6, 48, 168


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def ts(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


def mentions(pr, n):
    text = f"{pr['title']}\n{pr['body'] or ''}"
    return re.search(rf"(?:(?<![\w/])#|/issues/){n}\b", text) is not None


def stale(n, login, claimed_at, prs, now):
    """Why the claim lapsed, or None. claimed_at() is only called if needed."""
    mine = [p for p in prs if p["author"]["login"].lower() == login.lower() and mentions(p, n)]
    if mine:
        if any(now - ts(p["updatedAt"]) <= dt.timedelta(hours=DRAFT_HOURS if p["isDraft"] else READY_HOURS)
               for p in mine):
            return None
        return "its pull request has had no activity for too long"
    if now - claimed_at() > dt.timedelta(hours=CLAIM_HOURS):
        return f"no open pull request by {login} mentioned #{n} within {CLAIM_HOURS} hours"
    return None


def main():
    now = dt.datetime.now(dt.timezone.utc)
    prs = json.loads(gh("pr", "list", "--repo", REPO, "--state", "open", "--limit", "1000",
                        "--json", "number,title,body,isDraft,updatedAt,author"))
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "claimed", "--state", "open",
                           "--limit", "1000", "--json", "number,assignees"))
    for issue in issues:
        n = issue["number"]
        for login in [a["login"] for a in issue["assignees"]]:
            def claimed_at():
                out = gh("api", "--paginate", f"repos/{REPO}/issues/{n}/events?per_page=100", "--jq", ".[]")
                when = [ts(e["created_at"]) for e in map(json.loads, out.splitlines())
                        if e["event"] == "assigned" and (e.get("assignee") or {}).get("login") == login]
                return max(when) if when else now
            why = stale(n, login, claimed_at, prs, now)
            if why:
                gh("issue", "edit", str(n), "--repo", REPO, "--remove-assignee", login,
                   "--remove-label", "claimed", "--add-label", "available")
                gh("issue", "comment", str(n), "--repo", REPO, "--body",
                   f"Claim by {login} released automatically: {why}. Anyone may `/claim` it now.")
                print(f"released #{n} from {login}")


if __name__ == "__main__":
    main()
