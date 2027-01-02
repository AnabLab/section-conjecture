#!/usr/bin/env python3
"""Warn when an open goal silently drops a section variable.

    scripts/omitted-vars.py .lake/check/sorries.json [MAIN_TASKS_LOCK]

Lean includes a section `variable` in a theorem only if the statement mentions it
(or `include` names it), and an instance binder only if every variable it
mentions is included. So a hypothesis such as `[Fact p.Prime]` or
`[Algebra ℚ_[p] k]` disappears from a statement that never mentions `p`, and the
goal can become false (#678). For each open goal, this compares the `variable`
commands in scope at its line with the binder names of its elaborated type
(`binders` in sorries.json, written by scripts/Check.lean) and reports every
variable in scope that is missing, and every anonymous instance binder that
mentions one. A warning is not always a mistake: a variable may be unneeded.

GitHub shows at most ten warnings of a step. With the tasks.lock of main, only goals
that are not on main yet get one, for the review; the others are just printed.
"""

import json
import re
import sys

OPEN = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}
KEYWORDS = re.compile(r'^(theorem|lemma|def|abbrev|instance|structure|class|inductive|example|'
                      r'noncomputable|private|protected|@\[|attribute|open|namespace|section|end|'
                      r'variable|include|omit|universe|set_option|local|scoped|/--|/-!|#|alias|'
                      r'macro|syntax|notation|irreducible_def|initialize|deriving|mutual|opaque|axiom)\b')
IDENT = re.compile(r"[A-Za-z_\u0370-\u03ff\u1d00-\u1dbf\u2100-\u214f𝒜-𝔷α-ωΑ-Ω][\w'\u2080-\u209c₀-₉ᵢ-ᵪ!?\.\u0370-\u03ff𝒜-𝔷]*")


def strip_comments(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if src.startswith('/-', i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith('-/', i):
            depth -= 1
            i += 2
            continue
        if depth:
            out.append('\n' if src[i] == '\n' else ' ')
            i += 1
            continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i))
            i = j
            continue
        out.append(src[i])
        i += 1
    return ''.join(out)


def parse_binders(text):
    """Binder groups in `text`: list of (names, type, kind)."""
    res, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c in OPEN:
            close, depth, j = OPEN[c], 1, i + 1
            while j < n and depth:
                if text[j] == c:
                    depth += 1
                elif text[j] == close:
                    depth -= 1
                j += 1
            inner = text[i + 1:j - 1]
            if c == '[':
                m = re.match(r'\s*([^\s:]+)\s*:(?!=)(.*)$', inner, re.S)
                if m and IDENT.fullmatch(m.group(1)):
                    res.append(([m.group(1)], m.group(2).strip(), 'inst'))
                else:
                    res.append(([], inner.strip(), 'inst'))
            else:
                if ':' in inner:
                    names, ty = inner.split(':', 1)
                    res.append((names.split(), ty.strip(), {'(': 'expl', '{': 'impl', '⦃': 'strict'}[c]))
            i = j
        else:
            i += 1
    return res


def scopes_at(lines):
    """Yield, for each line index, the list of variable groups in scope."""
    stack = [[]]  # each scope: list of groups
    at = []
    pending = None  # accumulating a variable command
    for idx, line in enumerate(lines):
        s = line.strip()
        if pending is not None:
            if not s or (not line[0].isspace() and KEYWORDS.match(s)):
                stack[-1].extend(parse_binders(pending))
                pending = None
            else:
                pending += ' ' + line
                at.append([g for sc in stack for g in sc])
                continue
        m = re.match(r'^(noncomputable\s+)?section\b|^namespace\b', s)
        if m:
            stack.append([])
        elif re.match(r'^end\b', s):
            if len(stack) > 1:
                stack.pop()
        elif re.match(r'^variable\b', s):
            pending = s[len('variable'):]
        at.append([g for sc in stack for g in sc])
    return at


def tokens(ty):
    """Keep each identifier and its root, so `r.P.d` also gives `r`."""
    out = set()
    for t in IDENT.findall(ty):
        out.add(t)
        out.add(t.partition('.')[0])
    return out


def main():
    sorries = json.load(open(sys.argv[1]))
    try:
        known = {line.split()[0] for line in open(sys.argv[2]) if line.strip()}
    except (IndexError, OSError):
        known = set()
    cache, count = {}, 0
    for e in sorries:
        name, f, line = e['name'], e['file'], e['line']
        if e.get('kind') != 'theorem' or 'binders' not in e or line <= 0:
            continue
        if f not in cache:
            cache[f] = scopes_at(strip_comments(open(f).read()).split('\n'))
        groups = cache[f][line - 1]
        have = set(e['binders'])
        omitted = [(nm, ty) for names, ty, _ in groups for nm in names if nm not in have]
        om = {nm for nm, _ in omitted}
        lost = [ty for names, ty, kind in groups
                if kind == 'inst' and not names and tokens(ty) & om]
        if omitted or lost:
            count += 1
            what = [f"({nm} : {ty})" for nm, ty in omitted] + [f"[{ty}]" for ty in lost]
            where = f"{f}:{line}: " if name in known else f"::warning file={f},line={line}::"
            print(f"{where}{name} omits the section variables "
                  f"{', '.join(what)}. Lean drops variables that the statement does not mention; "
                  f"use `include ... in` if the goal needs them.")
    print(f">> open goals that omit section variables: {count}")


if __name__ == "__main__":
    main()
