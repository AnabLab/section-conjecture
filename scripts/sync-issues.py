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

A new goal belongs to a project (label `project`) if it comes from a pull request by the
project's owner that mentions the project. Then it is claimed for the owner.
Needs `gh` authenticated with permission to write issues.
"""
import importlib.util
import json
import os
import re
import subprocess
import sys
import time

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
MARK = re.compile(r"<!-- task: (\S+) -->")
_spec = importlib.util.spec_from_file_location(
    "extra_cache", os.path.join(os.path.dirname(os.path.abspath(__file__)), "extra-cache.py"))
extra = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(extra)


def gh(*args, stdin=None):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True,
                          input=stdin).stdout


PHASE2 = "SectionConjecture/Phase2/"  # proofs of the inputs that phase 1 assumes


def phase2_only(imports):
    """The modules that phase 2 imports, directly or not, and the main theorem doesn't.
    imports: {module: its imports}. Their goals belong to phase 2 wherever their file is."""
    def closure(roots):
        seen, todo = set(), list(roots)
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo += imports.get(m, ())
        return seen & set(imports)
    phase2 = closure(m for m in imports if m.startswith("SectionConjecture.Phase2."))
    return phase2 - closure(["SectionConjecture.Statement"])


def is_phase2(path, only):
    return path.startswith(PHASE2) or path.removesuffix(".lean").replace("/", ".") in only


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


def labels(goal, only=frozenset()):
    """The labels of a new issue. Authors mark two kinds of goals in the docstring.
    only: the modules that only phase 2 uses."""
    doc = " ".join(goal["doc"].split())
    phase2 = is_phase2(goal["file"], only)
    out = ["task", "area:phase-2" if phase2 else area(goal["file"])]
    # A sorried definition is a design gap: filling it with the wrong data
    # makes later goals meaningless, so only maintainers take those.
    if goal["kind"] == "definition":
        out.append("reserved")
    else:
        out.append("available")
        if doc.startswith("**Standard result.**"):
            out.append("standard-result")  # a well-known theorem; to be proved like any other goal
        if not phase2:
            out.append("priority")  # phase 1 waits for it; agents take these first
    if "needs further decomposition" in doc:
        out.append("needs-decomposition")
    return out


def missing(goals, tracked, closed, since):
    """The open goals that need a new issue. closed: [(goal, closed at)] of closed
    issues; since: the commit's date. Dates are ISO strings in UTC."""
    later = {name for name, when in closed if when > since}
    return [n for n in sorted(goals) if n not in tracked and n not in later]


def project_of(pulls, projects):
    """(project, owner) for a goal that comes from one of these pull requests, or None.
    pulls: [{login, body}]; projects: {number: the logins holding it}."""
    for p in pulls:
        for n in map(int, re.findall(r"(?<![\w/])#(\d+)\b", p["body"] or "")):
            if p["login"].lower() in projects.get(n, ()):
                return n, p["login"].lower()
    return None


def pulls_of(path, commit):
    """The pull requests that the last commit to a file came from."""
    sha = json.loads(gh("api", f"repos/{REPO}/commits?path={path}&sha={commit}&per_page=1"))[0]["sha"]
    return [{"login": p["user"]["login"], "body": p["body"]}
            for p in json.loads(gh("api", f"repos/{REPO}/commits/{sha}/pulls"))]


def main():
    goals = {g["name"]: g for g in json.load(open(sys.argv[1]))}
    commit = sys.argv[2]
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "task", "--state", "open",
                           "--limit", "2000", "--json", "number,body,labels"))
    names = {i["number"]: [l["name"] for l in i["labels"]] for i in issues}
    projects = {n: [l[3:].lower() for l in ls if l.startswith("by:")] for n, ls in names.items() if "project" in ls}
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
    only = phase2_only(extra.project())
    for name in missing(goals, tracked, closed, since):
        goal = goals[name]
        short = name.removeprefix("SectionConjecture.")
        is_def = goal["kind"] == "definition"
        own = None
        if any(projects.values()):
            try:
                own = project_of(pulls_of(goal["file"], commit), projects)
            except (subprocess.CalledProcessError, LookupError) as e:  # the issue matters more
                print(f"cannot tell whether {name} belongs to a project: {e}")
        ls = labels(goal, only)
        if own and "available" in ls:
            ls = [l for l in ls if l != "available"] + ["claimed", f"by:{own[1]}"]
        url = gh("issue", "create", "--repo", REPO,
                 "--title", f"{'Define' if is_def else 'Prove'} {short}",
                 "--label", ",".join(ls), "--body-file", "-", stdin=body(goal, commit))
        print(f"created issue for {name}" + (f", for {own[1]} in project #{own[0]}" if own else ""))
        if own:
            new = gh("api", f"repos/{REPO}/issues/{url.strip().rsplit('/', 1)[1]}", "--jq", ".id").strip()
            gh("api", "-X", "POST", f"repos/{REPO}/issues/{own[0]}/sub_issues", "-F", f"sub_issue_id={new}")
    for name, number in sorted(tracked.items()):
        if name not in goals:
            gh("issue", "close", str(number), "--repo", REPO, "--comment",
               f"`{name}` no longer uses `sorry` on main (as of {commit}). Closing.")
            print(f"closed #{number} ({name})")


if __name__ == "__main__":
    main()
