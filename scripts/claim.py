#!/usr/bin/env python3
"""Handle /claim and /release comments on task issues (run by claim.yml).

    /claim              claim this goal
    /claim file         claim this goal and the other available goals in its file
    /claim #12 #15      claim this goal and the listed ones
    /release            give this goal up
    /release #12 #15    give the listed goals up
    /release all        give up every goal you hold

Each run handles all comments that wait for an answer, oldest first: when all
runners are busy, one job for each comment would wait too long. An answer names the
comment it belongs to. The comment text is only ever parsed here, never passed to a shell.

A person may hold at most MAX_GOALS goals, not counting those that an open pull
request of theirs closes (unless it is a draft): these only wait for a review or
for the merge queue. If two people claim the same goal at the same moment, both
claims are recorded and then the earlier one is kept.
"""
import datetime as dt
import json
import os
import re
import subprocess
import sys
import time

import contributors

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
MAX_GOALS = 20
CLAIM_HOURS = 24  # see release-stale-claims.py
HERE = os.path.dirname(os.path.abspath(__file__))
WHERE = re.compile(r"\*\*Where:\*\* \[([^\]:]+):\d+\]")


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def is_trusted(login, assoc):
    if assoc in ("OWNER", "MEMBER", "COLLABORATOR"):
        return True
    with open(os.path.join(HERE, "..", ".github", "CODEOWNERS")) as f:
        owners = {w[1:].lower() for l in f if not l.startswith("#") for w in l.split() if w[0] == "@"}
    return login.lower() in contributors.trusted_logins() | owners


def holders(issue):
    """The logins holding an issue. The label `by:LOGIN` records a claim. GitHub
    assigns people without access only to issues they commented on, so the
    assignee alone would not do; it is set as well when GitHub allows it."""
    out = [l["name"][3:].lower() for l in issue["labels"] if l["name"].startswith("by:")]
    return list(dict.fromkeys(out + [a["login"].lower() for a in issue["assignees"]]))


def held_since(events, login):
    """The event with which the login's current claim began, or None."""
    for kind, who in (("labeled", lambda e: (e.get("label") or {}).get("name", "")[3:]),
                      ("assigned", lambda e: (e.get("assignee") or {}).get("login", ""))):
        found = [e for e in events if e["event"] == kind and who(e).lower() == login
                 and (kind != "labeled" or e["label"]["name"].startswith("by:"))]
        if found:
            return max(found, key=lambda e: e["id"])
    return None


def events_of(n):
    out = gh("api", "--paginate", f"repos/{REPO}/issues/{n}/events?per_page=100", "--jq", ".[]")
    return [json.loads(line) for line in out.splitlines()]


def ensure_label(login):
    gh("label", "create", f"by:{login}", "--repo", REPO, "--force", "--color", "c5def5",
       "--description", f"Claimed by {login}")


def hold(n, login):
    gh("issue", "edit", str(n), "--repo", REPO, "--add-label", f"claimed,by:{login}",
       "--remove-label", "available,blocked")
    gh("api", "-X", "POST", f"repos/{REPO}/issues/{n}/assignees", "-f", f"assignees[]={login}")


def drop(n, login, free=True):
    """End a claim; with `free`, the goal becomes available again."""
    issue = json.loads(gh("issue", "view", str(n), "--repo", REPO, "--json", "labels"))
    labels = {l["name"].lower(): l["name"] for l in issue["labels"]}
    gone = [labels[k] for k in (f"by:{login}", *(["claimed"] if free else [])) if k in labels]
    args = ["--remove-label", ",".join(gone)] if gone else []
    if free:
        args += ["--add-label", "available"]
    if args:
        gh("issue", "edit", str(n), "--repo", REPO, *args)
    gh("api", "-X", "DELETE", f"repos/{REPO}/issues/{n}/assignees", "-f", f"assignees[]={login}")


def open_tasks():
    """number -> {file, labels, holders} for every open task issue."""
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "task", "--state", "open",
                           "--limit", "2000", "--json", "number,body,labels,assignees"))
    out = {}
    for i in issues:
        m = WHERE.search(i["body"] or "")
        out[i["number"]] = {"file": m.group(1) if m else None,
                            "labels": {l["name"] for l in i["labels"]}, "holders": holders(i)}
    return out


def blockers(n):
    """The open issues that a work item waits for (scripts/work-items.py)."""
    out = gh("api", f"repos/{REPO}/issues/{n}/dependencies/blocked_by", "--jq",
             '.[] | select(.state == "open") | .number')
    return [int(line) for line in out.split()]


def finished(login):
    """The goals that an open pull request of `login` closes, unless it is a draft."""
    try:
        prs = json.loads(gh("pr", "list", "--repo", REPO, "--state", "open", "--author", login,
                            "--limit", "200", "--json", "isDraft,closingIssuesReferences"))
    except subprocess.CalledProcessError:
        return set()  # then every goal counts
    return {i["number"] for p in prs if not p["isDraft"] for i in p["closingIssuesReferences"]}


def refusal(n, login, tasks):
    """Why `login` cannot claim goal n, or None."""
    t = tasks.get(n)
    if t is None:
        return "not an open task"
    if "reserved" in t["labels"]:
        return "on hold or reserved for the maintainers"
    if login in t["holders"]:
        return "you already hold it"
    if t["holders"]:
        return f"already claimed by {t['holders'][0]}"
    if "work-item" in t["labels"] and (waits := blockers(n)):
        return f"it waits for {', '.join(f'#{w}' for w in waits)} and becomes available when that is done"
    return None


def first_holder(n):
    """The login whose claim on goal n is the oldest."""
    issue = json.loads(gh("issue", "view", str(n), "--repo", REPO, "--json", "labels,assignees"))
    events = events_of(n)
    since = {h: held_since(events, h) for h in holders(issue)}
    return min(since, key=lambda h: since[h]["id"] if since[h] else 0, default=None)


def claim(issue, words, login, tasks, sleep=time.sleep):
    if words[:1] == ["file"]:
        here = tasks.get(issue, {}).get("file")
        others = [n for n, t in sorted(tasks.items())
                  if here and n != issue and t["file"] == here and "available" in t["labels"]
                  and "needs-decomposition" not in t["labels"] and refusal(n, login, tasks) is None]
    else:
        others = [int(w.lstrip("#")) for w in words if re.fullmatch(r"#?\d+", w)]
    wanted = list(dict.fromkeys([issue, *others]))
    mine = {n for n, t in tasks.items() if login in t["holders"]}
    if len(mine) + len(wanted) > MAX_GOALS:
        mine -= finished(login)
    held = len(mine)
    got, notes = [], []
    for n in wanted:
        why = refusal(n, login, tasks)
        if why is None and held + len(got) >= MAX_GOALS:
            why = f"you would hold more than {MAX_GOALS} goals without a finished pull request"
        if why:
            notes.append(f"#{n}: {why}.")
            continue
        if not got:
            ensure_label(login)
        hold(n, login)
        got.append(n)
    if got:
        sleep(3)
        for n in list(got):
            winner = first_holder(n)
            if winner != login:
                drop(n, login, free=winner is None)
                got.remove(n)
                notes.append(f"#{n}: {winner} claimed it at the same moment, slightly earlier."
                             if winner else f"#{n}: the claim could not be recorded; please try again.")
    text = ""
    if got:
        listed = ", ".join(f"#{n}" for n in got)
        text = (f"Claimed by {login}: {listed}. A claim lapses after {CLAIM_HOURS} hours unless an open pull "
                f"request by {login} mentions the goal's number. One pull request may close several goals. `/release` gives "
                "a goal up.")
    if notes:
        text += ("\n\nNot claimed: " if got else "Not claimed. ") + " ".join(notes)
    return text


def release(issue, words, login, tasks):
    if words[:1] == ["all"]:
        wanted = [n for n, t in sorted(tasks.items()) if login in t["holders"]]
    else:
        wanted = [int(w.lstrip("#")) for w in words if re.fullmatch(r"#?\d+", w)] or [issue]
    done, notes = [], []
    for n in wanted:
        if login not in tasks.get(n, {}).get("holders", []):
            notes.append(f"#{n}: you don't hold it.")
            continue
        drop(n, login)
        done.append(n)
    text = f"Released by {login}: {', '.join(f'#{n}' for n in done)}. Anyone may `/claim`." if done else ""
    return (text + " " + " ".join(notes)).strip() or f"{login} holds no goals."


def respond(issue, login, assoc, body, sleep=time.sleep):
    words = (body.strip().splitlines() or [""])[0].replace(",", " ").split()
    if not words or words[0] not in ("/claim", "/release"):
        return None
    login = login.lower()
    if words[0] == "/release":
        return release(issue, words[1:], login, open_tasks())
    if not is_trusted(login, assoc):
        return (f"{login} is not on the trusted-contributor list yet. To be added, "
                f"[propose a change to the list]({contributors.URL}) with your login. "
                "It takes effect as soon as a maintainer accepts it; then comment `/claim` again.")
    return claim(issue, words[1:], login, open_tasks(), sleep)


ANSWER = re.compile(r"<!-- answers (\d+) -->")
OLD_ANSWER = re.compile(r"Claimed by |Released by |Not claimed|#\d+: |\S+ holds no goals|\S+ is not on the trusted")


def waiting(comments):
    """The /claim and /release comments on issues that have no answer yet, oldest first."""
    comments = sorted(comments, key=lambda c: c["id"])
    number = lambda c: int(c["issue_url"].rsplit("/", 1)[1])
    answered, old = set(), {}
    for c in comments:
        if c["user"]["type"] != "Bot" and c["author_association"] not in ("OWNER", "MEMBER"):
            continue
        body = c["body"] or ""
        answered |= {int(i) for i in ANSWER.findall(body)}
        if c["user"]["type"] == "Bot" and OLD_ANSWER.match(body) and not ANSWER.search(body):
            old[number(c)] = c["id"]  # an answer from before they named the comment
    return [(number(c), c) for c in comments
            if re.match(r"/(claim|release)\b", c["body"] or "") and "/pull/" not in c["html_url"]
            and c["id"] not in answered and c["id"] > old.get(number(c), 0)]


def main(hours=6):
    since = dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=hours)
    out = gh("api", "--paginate", f"repos/{REPO}/issues/comments?since={since:%Y-%m-%dT%H:%M:%SZ}"
             "&per_page=100", "--jq", ".[] | {id, issue_url, html_url, body, author_association,"
             " user: {login: .user.login, type: .user.type}}")
    status = 0
    for n, c in waiting(map(json.loads, out.splitlines())):
        try:
            text = respond(n, c["user"]["login"], c["author_association"], c["body"])
            if text:
                print(f"#{n}: {text}")
                gh("issue", "comment", str(n), "--repo", REPO, "--body", f"{text}\n\n<!-- answers {c['id']} -->")
        except Exception as e:  # keep going for the others
            print(f"#{n}: {e}", file=sys.stderr)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
