#!/usr/bin/env python3
"""List the goals you can claim now, grouped by file. Read-only.

    python3 scripts/tasks.py            # all files, those with most goals first
    python3 scripts/tasks.py --pick     # one file, chosen at random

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
WHERE = re.compile(r"\*\*Where:\*\* \[([^\]:]+):(\d+)\]")


def main():
    issues = json.loads(subprocess.run(
        ["gh", "issue", "list", "--repo", REPO, "--label", "task", "--label", "available",
         "--state", "open", "--limit", "2000", "--json", "number,title,body,labels,assignees"],
        check=True, capture_output=True, text=True).stdout)
    files = collections.defaultdict(list)
    for i in issues:
        labels = {l["name"] for l in i["labels"]}
        if "reserved" in labels or i["assignees"]:
            continue
        m = WHERE.search(i["body"] or "")
        big = "  (large: reduce it to smaller lemmas)" if "needs-decomposition" in labels else ""
        files[m.group(1) if m else "?"].append((int(m.group(2)) if m else 0, i["number"], i["title"] + big))
    groups = sorted(files.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    if "--pick" in sys.argv and groups:
        groups = [random.choice(groups)]
    for file, goals in groups:
        print(f"{file} ({len(goals)})")
        for _, n, title in sorted(goals):
            print(f"  #{n}\t{title}")


if __name__ == "__main__":
    main()
