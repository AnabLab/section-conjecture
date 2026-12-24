#!/usr/bin/env python3
"""Keep the claims on task issues in line with the open pull requests.

A goal that nobody holds is claimed for the author of an open pull request that
says `closes #N`, so that nobody else starts on it.

A claim lapses 6 hours after it was made unless an open pull request by the
claimant mentions the issue. A draft keeps it for 48 hours after its last
update, a pull request that is ready for 7 days (it may be waiting for others).

A project (label `project`) lapses only after 24 hours without a pull request of its
owner, open or merged, that mentions it. The owner's claims on its goals last as long.
Needs `gh` authenticated with permission to write issues.
"""
import datetime as dt
import importlib.util
import json
import os
import re
import subprocess

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
CLAIM_HOURS, DRAFT_HOURS, READY_HOURS = 6, 48, 168
_spec = importlib.util.spec_from_file_location(
    "claim", os.path.join(os.path.dirname(os.path.abspath(__file__)), "claim.py"))
claim = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(claim)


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


def recently(prs, n, login, now):
    """Whether a pull request by login, open or not, mentioned project n in the last hours."""
    return any(p["author"]["login"].lower() == login.lower() and mentions(p, n)
               and now - ts(p["updatedAt"]) <= dt.timedelta(hours=claim.PROJECT_HOURS) for p in prs)


CLOSES = re.compile(r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?):?\s+#(\d+)\b", re.I)


def unclaimed(prs, tasks, trusted):
    """[(goal, login)] for goals an open pull request closes and nobody holds."""
    out = {}
    for p in sorted(prs, key=lambda p: p["number"]):
        login = p["author"]["login"].lower()
        for n in map(int, CLOSES.findall(p["body"] or "")):
            t = tasks.get(n)
            if t and not t["holders"] and "reserved" not in t["labels"] and trusted(login):
                out.setdefault(n, login)
    return sorted(out.items())


def main():
    now = dt.datetime.now(dt.timezone.utc)
    prs = json.loads(gh("pr", "list", "--repo", REPO, "--state", "open", "--base", "main", "--limit", "1000",
                        "--json", "number,title,body,isDraft,updatedAt,author"))
    for n, login in unclaimed(prs, claim.open_tasks(), lambda l: claim.is_trusted(l, "")):
        claim.ensure_label(login)
        claim.hold(n, login)
        print(f"#{n} claimed for {login}: an open pull request closes it")
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "claimed", "--state", "open",
                           "--limit", "1000", "--json", "number,assignees,labels"))
    is_project = {i["number"]: any(l["name"] == "project" for l in i["labels"]) for i in issues}
    kept = set()  # (goal, login) for the goals of a project whose owner is active
    for issue in sorted(issues, key=lambda i: not is_project[i["number"]]):
        n = issue["number"]
        for login in claim.holders(issue):
            def claimed_at():
                since = claim.held_since(claim.events_of(n), login)
                return ts(since["created_at"]) if since else now
            why = None if (n, login) in kept else stale(n, login, claimed_at, prs, now)
            if why and is_project[n]:
                recent = json.loads(gh("pr", "list", "--repo", REPO, "--author", login, "--state", "all",
                                       "--limit", "100", "--json", "title,body,updatedAt,author"))
                if now - claimed_at() <= dt.timedelta(hours=claim.PROJECT_HOURS) or recently(recent, n, login, now):
                    why = None
                else:
                    why = f"no pull request by {login} mentioned #{n} within {claim.PROJECT_HOURS} hours"
            if is_project[n] and not why:
                kept |= {(m, login) for m in claim.sub_issues(n)}
            if why:
                claim.drop(n, login)
                gh("issue", "comment", str(n), "--repo", REPO, "--body",
                   f"Claim by {login} released automatically: {why}. Anyone may `/claim` it now.")
                print(f"released #{n} from {login}")


if __name__ == "__main__":
    main()
