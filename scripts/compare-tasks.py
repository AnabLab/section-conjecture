#!/usr/bin/env python3
"""Fail if a pull request changes, renames or deletes an open goal of main.

    scripts/compare-tasks.py MAIN_TASKS_LOCK PR_TASKS_LOCK [PR_DECLS_LOCK]

A tasks.lock line is `<name> <statement hash> <theorem|definition> <full hash>
<stable hash>` (scripts/Check.lean). The full hash also covers every definition of
this project that the statement uses, so a goal cannot be weakened by changing a
definition. So does the stable hash, which ignores proofs and the names that Lean
gives to helper definitions. If both files have it, computed in the same way (the
part before the colon), it decides.

A goal may be proved, also from new lemmas with `sorry`. With PR_DECLS_LOCK, a
goal that no longer exists at all is an error. New open goals must be theorems.

Maintainers can allow a deliberate change by listing the goal's name in
scripts/statement-changes.txt (a protected file).
"""
import os
import sys

ALLOW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "statement-changes.txt")


def read(path):
    out = {}
    with open(path) as f:
        for line in f:
            p = line.split()
            if len(p) >= 2:
                out[p[0]] = (p[1], p[2] if len(p) > 2 else "theorem", *(p[3:5] + [None, None])[:2])
    return out


def allowed(path=ALLOW):
    try:
        with open(path) as f:
            return {l.split()[0] for l in f if l.strip() and not l.startswith("#")}
    except OSError:
        return set()


def comparable(a, b):
    """Whether two stable hashes exist and were computed in the same way: `2:HASH`, or `HASH` before."""
    return bool(a and b) and a.rpartition(":")[0] == b.rpartition(":")[0]


def same(a, b):
    """Whether two entries of `read` say the same."""
    if comparable(a[3], b[3]):
        return a[3] == b[3]
    return a[0] == b[0] and (a[2] == b[2] or not a[2] or not b[2])


def errors(main, pr, names=None, allow=frozenset()):
    out = []
    for n in sorted(main):
        if n in allow:
            continue
        if n not in pr:
            if names is not None and n not in names:
                out.append(f"the open goal {n} was deleted or renamed")
        elif not same(main[n], pr[n]):
            out.append(f"the statement of the open goal {n} changed" if main[n][0] != pr[n][0] else
                       f"a definition used by the open goal {n} changed, so the goal says something else")
    for n in sorted(pr):
        if n not in main and pr[n][1] == "definition" and n not in allow:
            out.append(f"new definition with sorry: {n}. Only theorems may be left with sorry")
    return out


def main(argv):
    base, pr = read(argv[0]), read(argv[1])
    names = None
    if len(argv) > 2 and os.path.exists(argv[2]):
        with open(argv[2]) as f:
            names = {l.rstrip("\n").split("\t")[3] for l in f if l.strip()}
    errs = errors(base, pr, names, allowed())
    for e in errs:
        print(f"::error::{e}")
    if errs:
        print("Open goals must keep saying what they say on main. If a statement or a definition is "
              "wrong, open an issue titled '[statement] ...' instead of changing it.")
        return 1
    print(f"open goals on main: {len(base)}; in this PR: {len(pr)}; statements unchanged")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
