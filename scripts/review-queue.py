#!/usr/bin/env python3
"""List the pull requests you could review now, oldest first.

    python3 scripts/review-queue.py

A pull request is listed when:
  * it is open and not a draft, and you did not author it;
  * its `build` check passed and its `review` status is not yet success;
  * nobody else posted a "reviewing" marker for its current head in the last
    2 hours; and
  * you have not already posted a verdict for its current head.
Read-only. See REVIEWING.md.
"""
import datetime as dt
import json
import os
import re
import subprocess

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
REVIEWING = re.compile(r"<!--\s*sc-reviewing:v1\s*(\{.*?\})\s*-->", re.S)
VERDICT = re.compile(r"<!--\s*sc-review:v1\s*(\{.*?\})\s*-->", re.S)
HOLD = dt.timedelta(hours=2)


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def lines(path):
    return [json.loads(l) for l in gh("api", "--paginate", path, "--jq", ".[]").splitlines()
            if l.strip()]


def heads(regex, body):
    out = []
    for m in regex.finditer(body or ""):
        try:
            out.append(json.loads(m.group(1)).get("head"))
        except json.JSONDecodeError:
            pass
    return out


def main():
    me = gh("api", "user", "--jq", ".login").strip().lower()
    now = dt.datetime.now(dt.timezone.utc)
    for pr in sorted(lines(f"repos/{REPO}/pulls?state=open&per_page=100"),
                     key=lambda p: p["created_at"]):
        if pr["draft"] or pr["user"]["login"].lower() == me:
            continue
        head = pr["head"]["sha"]
        runs = json.loads(gh("api", f"repos/{REPO}/commits/{head}/check-runs?per_page=100"))
        if not any(r["name"] == "build" and r["conclusion"] == "success"
                   for r in runs["check_runs"]):
            continue
        status = json.loads(gh("api", f"repos/{REPO}/commits/{head}/status"))
        if any(s["context"] == "review" and s["state"] == "success" for s in status["statuses"]):
            continue
        skip = False
        for c in lines(f"repos/{REPO}/issues/{pr['number']}/comments?per_page=100"):
            who = c["user"]["login"].lower()
            when = dt.datetime.fromisoformat(c["created_at"].replace("Z", "+00:00"))
            if who == me and head in heads(VERDICT, c["body"]):
                skip = True
            if who != me and head in heads(REVIEWING, c["body"]) and now - when < HOLD:
                skip = True
        if not skip:
            print(f"#{pr['number']}\t{pr['user']['login']}\t{pr['title']}\t{pr['html_url']}")


if __name__ == "__main__":
    main()
