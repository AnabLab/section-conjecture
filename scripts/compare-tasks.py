#!/usr/bin/env python3
"""Fail if a pull request changes the statement of an open goal.

    scripts/compare-tasks.py MAIN_TASKS_LOCK PR_TASKS_LOCK

Each file has lines `<declaration> <statement hash>` (written by
scripts/Check.lean). A goal that is still open on main may be proved, removed
or split into new lemmas, but its statement must not change: otherwise an
agent could "prove" a weakened statement. New goals are allowed.
"""
import sys


def read(path):
    out = {}
    with open(path) as f:
        for line in f:
            parts = line.split()
            if len(parts) == 2:
                out[parts[0]] = parts[1]
    return out


main, pr = read(sys.argv[1]), read(sys.argv[2])
changed = sorted(n for n in main if n in pr and main[n] != pr[n])
for n in changed:
    print(f"::error::the statement of the open goal {n} changed")
if changed:
    print("Statements of open goals must stay as they are on main. If a statement is "
          "wrong, open an issue labelled 'statement' instead of changing it.")
    sys.exit(1)
print(f"open goals on main: {len(main)}; in this PR: {len(pr)}; statements unchanged")
