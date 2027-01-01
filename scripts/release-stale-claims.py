#!/usr/bin/env python3
"""Keep the claims on task issues in line with the open pull requests.

A goal that nobody holds is claimed for the author of an active pull request that
says `closes #N`, so that nobody else starts on it.

A claim lapses if no open pull request by the claimant mentions the issue in time. A
draft keeps it for a while after its author last acted, a pull request that is ready for
longer (it may be waiting for others). The numbers of hours are in policy.ini.
Needs `gh` authenticated with permission to write issues.
"""
import datetime as dt
import importlib.util
import json
import os
import re
import subprocess
from urllib.parse import urlencode

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
_spec = importlib.util.spec_from_file_location(
    "claim", os.path.join(os.path.dirname(os.path.abspath(__file__)), "claim.py"))
claim = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(claim)
DRAFT_HOURS = claim.contributors.policy.getint("claims", "hours_with_draft")
READY_HOURS = claim.contributors.policy.getint("claims", "hours_with_ready_pull_request")


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def ts(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


def mentions(pr, n):
    text = f"{pr['title']}\n{pr['body'] or ''}"
    return re.search(rf"(?:(?<![\w/])#|/issues/){n}\b", text) is not None


def events(path, fields):
    # Keep unneeded data (including comment bodies) out of the result.
    out = gh("api", "--paginate", path, "--jq", ".[] | " + fields)
    return [json.loads(line) for line in out.splitlines() if line]


def author_active(pr, since):
    login = pr["author"]["login"].lower()
    timeline = events(f"repos/{REPO}/issues/{pr['number']}/timeline?per_page=100",
                      "{event, actor: .actor.login, user: .user.login, created_at, submitted_at, state}")
    for e in timeline:
        if e["event"] in ("ready_for_review", "convert_to_draft", "head_ref_force_pushed"):
            who, when = e["actor"], e["created_at"]
        elif e["event"] == "commented":
            who, when = e["user"], e["created_at"]
        elif e["event"] == "reviewed" and e["state"] == "commented":
            who, when = e["user"], e["submitted_at"]
        else:
            continue
        if (who or "").lower() == login and when and ts(when) >= since:
            return True

    # The commit may be old or written by someone else. Use the push to
    # this branch in its own repository (often a fork) and GitHub's actor.
    head = pr["headRepository"]
    if not head:
        return False
    ref = "refs/heads/" + pr["headRefName"]
    query = urlencode({"ref": ref, "actor": login, "per_page": 100})
    pushes = events(f"repos/{head['nameWithOwner']}/activity?{query}",
                    "{activity_type, actor: .actor.login, ref, timestamp}")
    return any(p["activity_type"] in ("push", "force_push") and p["ref"] == ref
               and (p["actor"] or "").lower() == login and ts(p["timestamp"]) >= since for p in pushes)


def active(pr, now):
    """None means leave claims alone until GitHub answers. One lookup per PR per run."""
    hours = DRAFT_HOURS if pr["isDraft"] else READY_HOURS
    since = now - dt.timedelta(hours=hours)
    if ts(pr["createdAt"]) >= since:
        return True
    # Someone else's comment also advances updatedAt. Use it only to rule out activity.
    if ts(pr["updatedAt"]) < since:
        return False
    if "authorActive" not in pr:
        try:
            pr["authorActive"] = author_active(pr, since)
        except subprocess.CalledProcessError:
            print(f"#{pr['number']}: cannot check author activity, leaving claims alone")
            pr["authorActive"] = None
    return pr["authorActive"]


def stale(n, login, claimed_at, prs, now):
    """Why the claim lapsed, or None. claimed_at() is only called if needed."""
    mine = [p for p in prs if p["author"]["login"].lower() == login.lower() and mentions(p, n)]
    if mine:
        if any(active(p, now) is not False for p in mine):
            return None
        return "the author has been inactive on the pull request for too long"
    if now - claimed_at() > dt.timedelta(hours=claim.CLAIM_HOURS):
        return f"no open pull request by {login} mentioned #{n} within {claim.CLAIM_HOURS} hours"
    return None


CLOSES = re.compile(r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?):?\s+#(\d{1,9})\b", re.I)


def unclaimed(prs, tasks, trusted, now):
    """[(goal, login)] for goals an active pull request closes and nobody holds."""
    out = {}
    for p in sorted(prs, key=lambda p: p["number"]):
        login = p["author"]["login"].lower()
        for n in map(int, CLOSES.findall(p["body"] or "")):
            t = tasks.get(n)
            if n in out or not t or t["holders"] or "reserved" in t["labels"]:
                continue
            if not active(p, now):
                continue
            try:
                if trusted(login):
                    out[n] = login
            except claim.contributors.Unanswered as e:
                print(f"#{n}: {e}")
                out[n] = None  # nobody gets it now; the next run asks again
    return sorted((n, login) for n, login in out.items() if login)


def main():
    now = dt.datetime.now(dt.timezone.utc)
    prs = json.loads(gh("pr", "list", "--repo", REPO, "--state", "open", "--base", "main", "--limit", "1000",
                        "--json", "number,title,body,isDraft,createdAt,updatedAt,author,headRepository,headRefName"))
    for n, login in unclaimed(prs, claim.open_tasks(), lambda l: claim.contributors.trusted(l, ""), now):
        claim.ensure_label(login)
        claim.hold(n, login)
        print(f"#{n} claimed for {login}: an open pull request closes it")
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "claimed", "--state", "open",
                           "--limit", "1000", "--json", "number,assignees,labels"))
    for issue in issues:
        n = issue["number"]
        for login in claim.holders(issue):
            def claimed_at():
                since = claim.held_since(claim.events_of(n), login)
                return ts(since["created_at"]) if since else now
            why = stale(n, login, claimed_at, prs, now)
            if why:
                claim.drop(n, login)
                gh("issue", "comment", str(n), "--repo", REPO, "--body",
                   f"Claim by {login} released automatically: {why}. Anyone may `/claim` it now.")
                print(f"released #{n} from {login}")


if __name__ == "__main__":
    main()
