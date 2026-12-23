#!/usr/bin/env python3
"""Fetch the project's own modules, compiled, from the merge queue's builds.

    python3 scripts/project-cache.py

CI stores the build of each commit that lands on main in the release
`project-builds` (job `project-cache` in .github/workflows/ci.yml). This takes the
newest one that your checkout contains. It installs the modules whose files, and
all project files they import, are the same here as in that commit. Everything else
stays as it is, so `lake build` compiles only what you changed. scripts/cache-get.sh
runs this. Don't run it during a `lake build`.
"""
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = os.environ.get("CACHE_REPO", "AnabLab/section-conjecture")
RELEASE = "project-builds"
BUILD = os.path.join(ROOT, ".lake", "build")
STAMP = os.path.join(ROOT, ".lake", "project-cache")
SUFFIX = ".tar.zst"
_spec = importlib.util.spec_from_file_location(
    "extra_cache", os.path.join(os.path.dirname(os.path.abspath(__file__)), "extra-cache.py"))
extra = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(extra)


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], check=True, capture_output=True,
                          text=True).stdout


def stored():
    """The commits that have a stored build."""
    path = f"repos/{REPO}/releases/tags/{RELEASE}"
    try:
        text = subprocess.run(["gh", "api", path], check=True, capture_output=True, text=True).stdout
    except (OSError, subprocess.CalledProcessError):
        try:
            with urllib.request.urlopen(f"https://api.github.com/{path}", timeout=30) as r:
                text = r.read().decode()
        except urllib.error.URLError as e:
            print(f">> can't list the stored builds: {e}")
            return set()
    return {a["name"].removesuffix(SUFFIX) for a in json.loads(text)["assets"]
            if a["name"].endswith(SUFFIX) and a["state"] == "uploaded"}


def newest(history, commits):
    """The first commit of the history (newest first) that has a stored build."""
    return next((c for c in history if c in commits), None)


def affected(imports, changed):
    """The changed modules and all modules that import them, directly or not."""
    users = {}
    for module, found in imports.items():
        for i in found:
            users.setdefault(i, set()).add(module)
    seen, stack = set(changed), list(changed)
    while stack:
        for m in users.get(stack.pop(), ()):
            if m not in seen:
                seen.add(m)
                stack.append(m)
    return seen


def changed_modules(commit):
    files = git("diff", "--name-only", "--no-renames", commit, "--", "SectionConjecture",
                "SectionConjecture.lean").splitlines()
    files += git("ls-files", "--others", "--exclude-standard", "--", "SectionConjecture").splitlines()
    return {f.removesuffix(".lean").replace("/", ".") for f in files if f.endswith(".lean")}


def module_of(name):
    """The module that a file of the archive belongs to."""
    path = re.sub(r"^(?:\./)?(?:lib/lean|ir)/", "", name)
    folder, _, last = path.rpartition("/")
    return (folder + "/" + last.split(".")[0]).strip("/").replace("/", ".")


def install(archive, skip):
    """Unpack all modules but `skip`. Each file appears whole, and a module's trace, by
    which Lake trusts the others, comes last."""
    os.makedirs(BUILD, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=os.path.dirname(BUILD)) as tmp:
        subprocess.run(["tar", "-I", "zstd", "-xf", archive, "-C", tmp], check=True)
        files = [os.path.relpath(os.path.join(d, n), tmp) for d, _, names in os.walk(tmp) for n in names]
        files = [f for f in files if module_of(f) not in skip]
        for f in sorted(files, key=lambda f: (f.endswith(".trace"), f)):
            target = os.path.join(BUILD, f)
            os.makedirs(os.path.dirname(target), exist_ok=True)
            os.replace(os.path.join(tmp, f), target)
    return sum(f.endswith(".trace") for f in files)


def present(commit, skip):
    """Whether an earlier run installed this build, except for modules in `skip`."""
    if not (os.path.exists(STAMP) and os.path.isdir(os.path.join(BUILD, "lib", "lean"))):
        return False
    with open(STAMP) as f:
        before, *skipped = f.read().split("\n")[:-1]
    return before == commit and set(skipped) <= skip


def main():
    commit = newest(git("rev-list", "--max-count=1000", "HEAD").split(), stored())
    if not commit:
        print(">> no stored build of this project fits your checkout; update it from main")
        return
    skip = affected(extra.project(), changed_modules(commit))
    if present(commit, skip):
        print(f">> the project build of {commit[:8]} is already here")
        return
    with tempfile.TemporaryDirectory() as tmp:
        archive = os.path.join(tmp, "build" + SUFFIX)
        url = f"https://github.com/{REPO}/releases/download/{RELEASE}/{commit}{SUFFIX}"
        subprocess.run(["curl", "-fsSL", "--retry", "3", "-o", archive, url], check=True)
        count = install(archive, skip)
    with open(STAMP, "w") as f:
        f.write("\n".join([commit, *sorted(skip)]) + "\n")
    print(f">> installed {count} compiled modules of this project from {commit[:8]}")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        sys.exit(__doc__)
    main()
