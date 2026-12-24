#!/usr/bin/env python3
"""Handle /claim and /release comments on task issues (run by claim.yml).

    /claim              claim this goal
    /claim file         claim this goal and the other available goals in its file
    /claim #12 #15      claim this goal and the listed ones
    /release            give this goal up
    /release #12 #15    give the listed goals up
    /release all        give up every goal you hold

A project (label `project`) is an issue for a whole result; its goals and work items are
its sub-issues on GitHub. `/claim` on it claims them too, and `/release` gives them up.

Reads ISSUE, LOGIN, ASSOC and BODY from the environment; the comment text is
only ever parsed here, never passed to a shell.

A person may hold at most MAX_GOALS goals. If two people claim the same goal at
the same moment, both claims are recorded and then the earlier one is kept.
"""
import json
import os
import re
import subprocess
import sys
import time

import contributors

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
MAX_GOALS = 20
CLAIM_HOURS, PROJECT_HOURS = 24, 48  # see release-stale-claims.py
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


def sub_issues(n):
    """The open issues that belong to a project."""
    out = gh("api", "--paginate", f"repos/{REPO}/issues/{n}/sub_issues?per_page=100", "--jq",
             '.[] | select(.state == "open") | .number')
    return [int(line) for line in out.split()]


def refusal(n, login, tasks, project=None):
    """Why `login` cannot claim goal n, or None. project: the project that login claims
    with it. The owner of a project decides in which order to do its items."""
    t = tasks.get(n)
    if t is None:
        return "not an open task"
    if "reserved" in t["labels"]:
        return "on hold or reserved for the maintainers"
    if login in t["holders"]:
        return "you already hold it"
    if t["holders"]:
        return f"already claimed by {t['holders'][0]}"
    if "work-item" in t["labels"] and (waits := blockers(n)) and not project and not any(
            n in sub_issues(p) for p, u in tasks.items() if "project" in u["labels"] and login in u["holders"]):
        return f"it waits for {', '.join(f'#{w}' for w in waits)} and becomes available when that is done"
    return None


def first_holder(n):
    """The login whose claim on goal n is the oldest."""
    issue = json.loads(gh("issue", "view", str(n), "--repo", REPO, "--json", "labels,assignees"))
    events = events_of(n)
    since = {h: held_since(events, h) for h in holders(issue)}
    return min(since, key=lambda h: since[h]["id"] if since[h] else 0, default=None)


def claim(issue, words, login, tasks, sleep=time.sleep):
    t = tasks.get(issue, {"labels": ()})  # its owner can claim a project again, for parts added later
    project = "project" in t["labels"] and (login in t["holders"] or refusal(issue, login, tasks) is None)
    if project:
        others = sub_issues(issue)
    elif words[:1] == ["file"]:
        here = tasks.get(issue, {}).get("file")
        others = [n for n, t in sorted(tasks.items())
                  if here and n != issue and t["file"] == here and "available" in t["labels"]
                  and "needs-decomposition" not in t["labels"] and refusal(n, login, tasks) is None]
    else:
        others = [int(w.lstrip("#")) for w in words if re.fullmatch(r"#?\d+", w)]
    wanted = list(dict.fromkeys([issue, *others]))
    held = sum(login in t["holders"] for t in tasks.values())
    got, notes = [], []
    for n in wanted:
        why = refusal(n, login, tasks, project=issue if project and n != issue else None)
        if why is None and held + len(got) >= MAX_GOALS:
            why = f"you would hold more than {MAX_GOALS} goals"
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
        if project:
            text += (f"\n\nThis is a project. Its goals stay yours as long as the project does. The project lapses "
                     f"after {PROJECT_HOURS} hours without an open or merged pull request that mentions #{issue}. New goals "
                     f"from a pull request of yours that mentions #{issue} are claimed for you. Offer the ones "
                     "you don't plan to do with `/release` on their issues.")
    if notes:
        text += ("\n\nNot claimed: " if got else "Not claimed. ") + " ".join(notes)
    return text


def release(issue, words, login, tasks):
    if words[:1] == ["all"]:
        wanted = [n for n, t in sorted(tasks.items()) if login in t["holders"]]
    else:
        wanted = [int(w.lstrip("#")) for w in words if re.fullmatch(r"#?\d+", w)] or [issue]
        for p in list(wanted):
            if "project" in tasks.get(p, {}).get("labels", ()) and login in tasks[p]["holders"]:
                wanted += [n for n in sub_issues(p) if login in tasks.get(n, {}).get("holders", [])]
        wanted = list(dict.fromkeys(wanted))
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


if __name__ == "__main__":
    n = int(os.environ["ISSUE"])
    text = respond(n, os.environ["LOGIN"], os.environ.get("ASSOC", ""), os.environ["BODY"])
    if text:
        print(text)
        gh("issue", "comment", str(n), "--repo", REPO, "--body", text)
    sys.exit(0)
