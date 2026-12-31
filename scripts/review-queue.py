#!/usr/bin/env python3
"""List the pull requests you could review now, oldest first.

    python3 scripts/review-queue.py

A pull request is listed when:
  * it is open and not a draft, and you did not author it;
  * its `build` check passed and its `review` status is still open: not passed,
    not waiting for the author's changes and not waiting for a code owner;
  * no other trusted reviewer has just posted a "reviewing" marker for its current
    head (policy.ini says for how long it counts); and
  * you have not already posted a verdict for its current head.
Read-only. See REVIEWING.md.
"""
import datetime as dt
import json
import os
import re
import subprocess

import contributors

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
REVIEWING = re.compile(r"<!--\s*sc-reviewing:v1\s*(\{.*?\})\s*-->", re.S)
VERDICT = re.compile(r"<!--\s*sc-review:v1\s*(\{.*?\})\s*-->", re.S)
HOLD = dt.timedelta(hours=contributors.policy.getint("reviews", "announcement_hours"))


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def lines(path):
    return [json.loads(l) for l in gh("api", "--paginate", path, "--jq", ".[]").split("\n")
            if l.strip()]


def heads(regex, body):
    """The commits that the markers in a comment name. One that can't be read names none."""
    out = []
    for text in contributors.marked(regex, body or ""):
        try:
            out.append(json.loads(text).get("head"))
        except Exception:
            pass
    return out


def writer(comment):
    return (comment["user"] or {"login": "ghost"})["login"].lower()


def may_hold(comment, author):
    """Only trusted reviewers can hold a pull request, not its author."""
    who = writer(comment)
    return who != author and contributors.trusted(who, comment.get("author_association") or "")


def main():
    me = gh("api", "user", "--jq", ".login").strip().lower()
    now = dt.datetime.now(dt.timezone.utc)
    for pr in sorted(lines(f"repos/{REPO}/pulls?state=open&base=main&per_page=100"),
                     key=lambda p: p["created_at"]):
        if pr["draft"] or pr["user"]["login"].lower() == me:
            continue
        head = pr["head"]["sha"]
        runs = json.loads(gh("api", f"repos/{REPO}/commits/{head}/check-runs?per_page=100"))
        if not any(r["name"] == "build" and r["conclusion"] == "success"
                   for r in runs["check_runs"]):
            continue
        status = json.loads(gh("api", f"repos/{REPO}/commits/{head}/status"))
        review = next((s for s in status["statuses"] if s["context"] == "review"), None)
        if review and (review["state"] != "pending" or
                       (review["description"] or "").startswith("needs a code owner")):
            continue
        skip = False
        for c in lines(f"repos/{REPO}/issues/{pr['number']}/comments?per_page=100"):
            who = writer(c)
            when = dt.datetime.fromisoformat(c["created_at"].replace("Z", "+00:00"))
            if who == me and head in heads(VERDICT, c["body"]):
                skip = True
            if who != me and now - when < HOLD and "sc-reviewing:v1" in (c["body"] or "") \
                    and may_hold(c, pr["user"]["login"].lower()) and head in heads(REVIEWING, c["body"]):
                skip = True
        if not skip:
            print(f"#{pr['number']}\t{pr['user']['login']}\t{pr['title']}\t{pr['html_url']}")


if __name__ == "__main__":
    main()
