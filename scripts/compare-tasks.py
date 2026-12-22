#!/usr/bin/env python3
"""Fail if a pull request changes the statement of an open goal.

    scripts/compare-tasks.py MAIN_TASKS_LOCK PR_TASKS_LOCK

Each file has lines `<declaration> <statement hash> [theorem|definition]`
(written by scripts/Check.lean). A goal that is still open on main may be
proved, removed or split into new lemmas, but its statement must not change:
otherwise an agent could "prove" a weakened statement. New sorried theorems
are allowed; new sorried definitions are not (only maintainers add those).
"""
import sys


def read(path):
    out = {}
    with open(path) as f:
        for line in f:
            parts = line.split()
            if len(parts) >= 2:
                out[parts[0]] = (parts[1], parts[2] if len(parts) > 2 else "theorem")
    return out


main, pr = read(sys.argv[1]), read(sys.argv[2])
changed = sorted(n for n in main if n in pr and main[n][0] != pr[n][0])
new_defs = sorted(n for n in pr if n not in main and pr[n][1] == "definition")
for n in new_defs:
    print(f"::error::new definition with sorry: {n}. Only theorems may be left with sorry.")
for n in changed:
    print(f"::error::the statement of the open goal {n} changed")
if changed:
    print("Statements of open goals must stay as they are on main. If a statement is "
          "wrong, open an issue labelled 'statement' instead of changing it.")
if changed or new_defs:
    sys.exit(1)
print(f"open goals on main: {len(main)}; in this PR: {len(pr)}; statements unchanged")
