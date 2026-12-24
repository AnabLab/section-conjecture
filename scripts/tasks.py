#!/usr/bin/env python3
"""List the goals you can claim now, grouped by file. Read-only.

    python3 scripts/tasks.py            # projects, then the files with priority goals, then the other files
    python3 scripts/tasks.py --pick     # one file, chosen at random, with a priority goal if there is one

Claim a whole group by commenting `/claim file` on one of its issues, or some of
them with `/claim #12 #15`.
"""
import collections
import json
import os
import random
import re
import subprocess
import sys

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
PROJECTS = "Projects: a whole result each. You decide how to split it, and its goals stay yours"
WHERE = re.compile(r"\*\*Where:\*\* \[([^\]:]+):(\d+)\]")


def groups_of(issues):
    """The claimable goals as (file, has a priority goal, goals), in the order to show them."""
    files = collections.defaultdict(list)
    first = set()
    for i in issues:
        labels = {l["name"] for l in i["labels"]}
        if "reserved" in labels or i["assignees"]:
            continue
        m = WHERE.search(i["body"] or "")
        file = m.group(1) if m else PROJECTS if "project" in labels else "Definitions and statements to build" if "work-item" in labels else "?"
        note = "  (large)" if "needs-decomposition" in labels else ""
        if "priority" in labels:
            first.add(file)
            note = "  PRIORITY" + note
        files[file].append((int(m.group(2)) if m else 0, i["number"], i["title"] + note))
    return sorted(((f, f in first, g) for f, g in files.items()), key=lambda t: (t[0] != PROJECTS, not t[1], -len(t[2]), t[0]))


def main():
    issues = json.loads(subprocess.run(
        ["gh", "issue", "list", "--repo", REPO, "--label", "task", "--label", "available",
         "--state", "open", "--limit", "2000", "--json", "number,title,body,labels,assignees"],
        check=True, capture_output=True, text=True).stdout)
    groups = groups_of(issues)
    if "--pick" in sys.argv:
        groups = [g for g in groups if g[0] != PROJECTS]  # those are a choice, not a lottery
    if "--pick" in sys.argv and groups:
        groups = [random.choice([g for g in groups if g[1]] or groups)]
    for file, _, goals in groups:
        print(f"{file} ({len(goals)})")
        for _, n, title in sorted(goals):
            print(f"  #{n}\t{title}")


if __name__ == "__main__":
    main()
