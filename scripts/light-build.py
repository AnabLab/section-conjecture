#!/usr/bin/env python3
"""Can CI compile only the files that a pull request changes?

    scripts/light-build.py plan MAIN_DIR PART_DIR
    scripts/light-build.py verify MAIN_DIR PART_DIR CHECK_DIR

Most of the compiling for a pull request used to be for files that only import what it changes,
and the merge queue compiles them again. If a pull request only adds proofs or open goals, they
hardly ever break. CI also builds the importers of an existing file that gains imports, since
new names or instances can break an unchanged consumer. It leaves other consumers to
the merge queue, which always compiles and checks the whole project before anything lands. There,
scripts/queue-compare.py also finds out whether another file says something else now.

`plan` decides from the changed files, and from what the merge queue has found out about this pull
request before (GITHUB_REF, `gh`). It prints the modules to compile, and writes to PART_DIR
what CI on main published (MAIN_DIR: decls.lock, tasks.lock, main.sha), restricted to the modules
that will be loaded, so that scripts/check.sh and scripts/classify-pr.py can compare with it.
`verify` decides again after the checks (CHECK_DIR is .lake/check): every declaration of main in
the loaded modules must still be there and say the same, and no new name may exist elsewhere. If
the answer is no, CI builds everything, as it does in the merge queue. Anything unclear is a no.

Run in a checkout of the pull request's merge commit (HEAD^1 is main). With GITHUB_OUTPUT set,
`plan` writes modules=..., and `verify` enough=true|false. Both always exit 0.
"""
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


sys.path.insert(0, HERE)  # review-gate.py imports contributors.py
classify = load("classify-pr")
gate = load("review-gate")


def changed():
    """[(status, file)] of the pull request."""
    out = subprocess.run(["git", "diff", "--name-status", "--no-renames", "HEAD^1", "HEAD"],
                         check=True, capture_output=True, text=True).stdout
    return [tuple(line.split("\t", 1)) for line in out.splitlines()]


def refusal(changes, patterns):
    """Why these changes need a full build, or None."""
    for status, f in changes:
        if status not in ("A", "M"):
            return f"it deletes {f}"
        if not (classify.LEAN.fullmatch(f) or classify.NOTES.fullmatch(f)):
            return f"it changes {f}"
        if classify.protected(f, patterns):
            return f"it changes the protected file {f}"
    if not any(f.endswith(".lean") for _, f in changes):
        return "it changes no Lean file"
    return None


def history(number):
    """Why the merge queue's experience with this pull request calls for a full build, or None."""
    if gate.asked_for_review(number)[0]:
        return "the merge queue found that it changes what another file says"
    runs = json.loads(gate.gh("api", f"repos/{gate.REPO}/actions/workflows/ci.yml/runs"
                                     "?event=merge_group&status=failure&per_page=100"))["workflow_runs"]
    if any(f"/pr-{number}-" in (r["head_branch"] or "") for r in runs):
        return "its build in the merge queue has failed before"
    return None


def closure(graph, modules):
    """The project's modules that `modules` import, directly or not, and themselves."""
    seen, todo = set(), list(modules)
    while todo:
        m = todo.pop()
        if m in graph and m not in seen:
            seen.add(m)
            todo += graph[m]
    return seen


# Bound extra targets on the two-compiler runner. Never truncate a dependency chain.
MAX_IMPORTERS = 64


def scope(changes):
    """Return the targets for Lake and the corresponding scope for both lock checks."""
    cache = load("project-cache")
    graph = cache.extra.project()
    changed_modules, expanded = set(), set()
    for status, path in changes:
        if not path.endswith(".lean"):
            continue
        module = classify.module(path)
        changed_modules.add(module)
        if status == "M":
            old = cache.extra.imports(cache.git("show", f"HEAD^1:{path}"))
            if set(graph[module]).difference(old):
                expanded.add(module)
    extra = cache.affected(graph, expanded) - changed_modules if expanded else set()
    if len(extra) > MAX_IMPORTERS:
        raise ValueError(f"new imports require {len(extra)} extra targets (limit {MAX_IMPORTERS})")
    if any(not re.fullmatch(r"SectionConjecture(?:\.\w+)*", m) for m in extra):
        raise ValueError("unexpected importer name")
    targets = sorted(changed_modules | extra)
    return targets, closure(graph, targets)


def restrict(main_dir, part_dir, loaded):
    """Copy what main published, without the declarations and goals of other modules."""
    os.makedirs(part_dir, exist_ok=True)
    shutil.copy(os.path.join(main_dir, "main.sha"), part_dir)
    names = set()
    with open(os.path.join(main_dir, "decls.lock")) as f, \
            open(os.path.join(part_dir, "decls.lock"), "w") as out:
        for line in f:
            parts = line.rstrip("\n").split("\t")
            if parts[0] in loaded:
                out.write(line)
                names.add(parts[3])
    with open(os.path.join(main_dir, "tasks.lock")) as f, \
            open(os.path.join(part_dir, "tasks.lock"), "w") as out:
        out.writelines(line for line in f if line.split() and line.split()[0] in names)


def objections(why, base, pr, changes, loaded, moved=frozenset()):
    """Why the light build isn't enough. `why`: why the pull request needs a review, according to
    scripts/classify-pr.py. A new open goal needs one, but breaks other files as rarely as a new
    proof. `base`, `pr`: the declarations of main and of the light build. `changes`: the modules
    that the pull request changes; main itself has a few theorems twice, in different modules."""
    out = [w for w in why if not w.startswith("adds the open goal ")]
    for name, (here, *_) in pr.items():
        module = base.get(name, ("",))[0]
        if here in changes and module and module not in loaded and module not in moved:
            out.append(f"declares {name}, which {module} declares too")
    return out


def plan(main_dir, part_dir):
    changes = changed()
    why = (refusal(changes, classify.owned_patterns(".github/CODEOWNERS"))
           or history(re.fullmatch(r"refs/pull/(\d+)/merge", os.environ["GITHUB_REF"])[1]))
    if why:
        print(f"A full build, because {why}.")
        return
    try:
        modules, loaded = scope(changes)
    except ValueError as e:
        print(f"A full build, because {e}.")
        return
    restrict(main_dir, part_dir, loaded)
    print("Compiling changed files, consumers of new imports and their dependencies:")
    print("\n".join(f"  {m}" for m in modules))
    output("modules", " ".join(modules))


def verify(main_dir, part_dir, check_dir):
    changes = changed()
    modules = [classify.module(f) for _, f in changes if f.endswith(".lean")]
    _, loaded = scope(changes)
    why, moved = classify.compare(part_dir, check_dir)
    why = objections(why, classify.read_decls(os.path.join(main_dir, "decls.lock")),
                     classify.read_decls(os.path.join(check_dir, "decls.lock")), set(modules), loaded,
                     {classify.module(f) for f in moved if f.endswith(".lean")})
    if why:
        print("Now a full build, because this pull request")
        print("\n".join(f"  - {w}" for w in why[:20]))
    else:
        print("No statement or definition in these files changed. The merge queue compiles and compares the others.")
    output("enough", "false" if why else "true")


def output(name, value):
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(f"{name}={value}\n")


if __name__ == "__main__":
    try:
        {"plan": plan, "verify": verify}[sys.argv[1]](*sys.argv[2:])
    except Exception as e:  # whatever it is, the full build answers the question
        print(f"A full build, because something went wrong here: {type(e).__name__}: {e}")
