#!/usr/bin/env python3
"""Keep one GitHub issue per open goal (declaration with `sorry`) on main.

    scripts/sync-issues.py SORRIES_JSON COMMIT

SORRIES_JSON is .lake/check/sorries.json from scripts/Check.lean. For every
open goal without an open issue, create one (labels `task`, `available` and an
`area:` label), and update issues whose text is out of date. Close the issues
whose goal no longer has a `sorry` on main.

Pull requests close their issues when they merge, and CI for an older commit may
finish after that. So a goal whose issue was closed after COMMIT is not open any
more, and gets no new issue.
Needs `gh` authenticated with permission to write issues.
"""
import json
import os
import re
import subprocess
import sys
import time

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
MARK = re.compile(r"<!-- task: (\S+) -->")


def gh(*args, stdin=None):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True,
                          input=stdin).stdout


PHASE2 = "SectionConjecture/Phase2/"  # proofs of the inputs that phase 1 assumes


def area(path):
    for prefix, label in [(PHASE2, "area:phase-2"),
                          ("SectionConjecture/LogBound", "area:logbound"),
                          ("SectionConjecture/PartI", "area:part-i"),
                          ("SectionConjecture/Inputs", "area:inputs")]:
        if path.startswith(prefix):
            return label
    return "area:foundations"


def statement(path, line):
    try:
        with open(path) as f:
            lines = f.read().split("\n")
    except OSError:
        return ""
    out = []
    for l in lines[max(line - 1, 0):max(line - 1, 0) + 40]:
        out.append(l)
        if ":= by" in l or l.rstrip().endswith(":=") or l.rstrip().endswith("where"):
            break
    return "\n".join(out)


ADDENDUM = f"""
**If it cites Sections 14 or 18–23 or Appendices A–C,** also read the manuscript's addendum: the
[index](https://github.com/{REPO}/blob/main/blueprint/Addendum.md) shows which result to look at.
"""


def body(goal, commit):
    url = f"https://github.com/{REPO}/blob/{commit}/{goal['file']}#L{goal['line']}"
    doc = goal["doc"].strip() or "(no docstring)"
    more = ADDENDUM if goal["file"].startswith("SectionConjecture/LogBound/") else ""
    return f"""**Open goal:** `{goal['name']}` ({goal['kind']})
**Where:** [{goal['file']}:{goal['line']}]({url})

{doc}

```lean
{statement(goal['file'], goal['line'])}
```

**How to work on this.** Follow [AGENTS.md](https://github.com/{REPO}/blob/main/AGENTS.md).
Comment `/claim` to claim this goal, `/claim file` to also claim the other available goals in
its file, and `/release` to give it up. One pull request may close several goals. Do not change
the statement or a definition it uses: CI rejects that. If the goal is too big, reduce it to
smaller lemmas with `sorry` (each becomes a new issue automatically). If the statement looks
false, open an issue titled `[statement] ...` instead.

**Check the [errata](https://github.com/{REPO}/blob/main/manuscript/ERRATA.md)** for the passage this goal cites before
you formalize it.
{more}
This issue is maintained automatically and closes when the `sorry` is gone from main.
<!-- task: {goal['name']} -->"""


def settled(text):
    """An issue body without what changes with every commit (link and line)."""
    text = re.sub(r"\]\(https://github\.com/[^)]*#L\d+\)", "]", text.replace("\r\n", "\n"))
    return re.sub(r"(\*\*Where:\*\* \[[^\]:]+):\d+\]", r"\1]", text).strip()


def labels(goal):
    """The labels of a new issue. Authors mark two kinds of goals in the docstring."""
    doc = " ".join(goal["doc"].split())
    out = ["task", area(goal["file"])]
    # A sorried definition is a design gap: filling it with the wrong data
    # makes later goals meaningless, so only maintainers take those.
    if goal["kind"] == "definition":
        out.append("reserved")
    elif doc.startswith("**Standard result.**"):
        out += ["standard-result", "reserved"]  # phase 1 may assume it, if a maintainer agrees
    else:
        out.append("available")
        if not goal["file"].startswith(PHASE2):
            out.append("priority")  # phase 1 waits for it; agents take these first
    if "needs further decomposition" in doc:
        out.append("needs-decomposition")
    return out


def missing(goals, tracked, closed, since):
    """The open goals that need a new issue. closed: [(goal, closed at)] of closed
    issues; since: the commit's date. Dates are ISO strings in UTC."""
    later = {name for name, when in closed if when > since}
    return [n for n in sorted(goals) if n not in tracked and n not in later]


def main():
    goals = {g["name"]: g for g in json.load(open(sys.argv[1]))}
    commit = sys.argv[2]
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "task", "--state", "open",
                           "--limit", "2000", "--json", "number,body"))
    tracked = {}
    for issue in issues:
        m = MARK.search(issue["body"] or "")
        if m:
            tracked[m.group(1)] = issue["number"]
            goal = goals.get(m.group(1))
            if goal and settled(body(goal, commit)) != settled(issue["body"]):
                gh("issue", "edit", str(issue["number"]), "--repo", REPO, "--body-file", "-",
                   stdin=body(goal, commit))
                print(f"updated #{issue['number']} ({goal['name']})")
                time.sleep(1)
    closed = [(m.group(1), i["closedAt"]) for i in json.loads(
        gh("issue", "list", "--repo", REPO, "--label", "task", "--state", "closed",
           "--limit", "5000", "--json", "body,closedAt")) if (m := MARK.search(i["body"] or ""))]
    since = gh("api", f"repos/{REPO}/commits/{commit}", "--jq", ".commit.committer.date").strip()
    for name in missing(goals, tracked, closed, since):
        goal = goals[name]
        short = name.removeprefix("SectionConjecture.")
        is_def = goal["kind"] == "definition"
        gh("issue", "create", "--repo", REPO,
           "--title", f"{'Define' if is_def else 'Prove'} {short}",
           "--label", ",".join(labels(goal)), "--body-file", "-", stdin=body(goal, commit))
        print(f"created issue for {name}")
    for name, number in sorted(tracked.items()):
        if name not in goals:
            gh("issue", "close", str(number), "--repo", REPO, "--comment",
               f"`{name}` no longer uses `sorry` on main (as of {commit}). Closing.")
            print(f"closed #{number} ({name})")


if __name__ == "__main__":
    main()
