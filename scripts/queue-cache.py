#!/usr/bin/env python3
"""Share compiled modules between the entries of the merge queue that are being tested.

    python3 scripts/queue-cache.py get           # before a build, or a part of one
    python3 scripts/queue-cache.py order         # the modules to compile, in an order for this run
    python3 scripts/queue-cache.py record        # after a whole build that succeeded
    python3 scripts/queue-cache.py put FOLDER    # after a build, or a part of one

Each entry contains all entries ahead of it, so without this, each compiles their
modules again: about 90% of all compiling in the queue was such repetition. `put`
packs what this run has compiled or taken over; the workflow uploads FOLDER as an
artifact `queue-modules-...`. `get` takes from the newest such artifacts the
modules that this checkout needs and doesn't have.

A module fits if its file and all project files that it imports, directly or
not, are the same (`hashes`). Lake decides on its own whether it accepts a
compiled module, by the trace beside it. So a wrong module here would only be
compiled again. Artifacts count only if they come from a run of this repository's
merge queue, whose pull requests have passed review. Used by .github/workflows/ci.yml.
"""
import datetime as dt
import hashlib
import importlib.util
import json
import os
import random
import subprocess
import sys
import tempfile
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
RUN = int(os.environ.get("GITHUB_RUN_ID", "0"))
BUILD = os.path.join(ROOT, ".lake", "build")
INDEX = "modules.json"  # in BUILD: the hash of each module that is compiled there
PREFIX = "queue-modules-"
MOST = 4  # artifacts per `get`; each holds all that its run has compiled or taken over
HOURS = 3
_spec = importlib.util.spec_from_file_location("project_cache", os.path.join(HERE, "project-cache.py"))
project_cache = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(project_cache)


def dependencies():
    """A key for everything outside the project's own files."""
    out = hashlib.sha256()
    for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json", "scripts/patch-oai-deps.sh",
                 "scripts/TauCeti-compat.patch", "scripts/Stacks-compat.patch"):
        with open(os.path.join(ROOT, name), "rb") as f:
            out.update(f.read() + b"\0")
    return out.hexdigest()


def hashes(imports, source, salt=""):
    """{module: a hash of its file and all project files it imports, directly or not}."""
    out = {}
    for top in imports:
        stack = [top]
        while stack:
            module = stack[-1]
            todo = [i for i in imports[module] if i in imports and i not in out]
            if module in out or not todo:
                stack.pop()
                if module not in out:
                    used = [f"{i} {out[i]}" for i in sorted(set(imports[module]) & set(imports))]
                    text = "\0".join([salt, source(module), *used])
                    out[module] = hashlib.sha256(text.encode()).hexdigest()[:24]
            else:
                stack += todo
    return out


def wanted():
    """The hashes of this checkout's modules."""
    def source(module):
        with open(os.path.join(ROOT, *module.split(".")) + ".lean", errors="replace") as f:
            return f.read()
    return hashes(project_cache.extra.project(), source, dependencies())


def trace(module):
    """A mark that changes whenever Lake finishes compiling the module here."""
    try:
        s = os.stat(os.path.join(BUILD, "lib", "lean", *module.split(".")) + ".trace")
        return [s.st_mtime_ns, s.st_size]
    except FileNotFoundError:
        return None


def load(want):
    """What BUILD holds: {"run": the run that wrote this, "have": the hashes of the modules here,
    "new": those that this run compiled or took over, "traces": the marks when it was written}."""
    traces = {m: trace(m) for m in want}
    try:
        with open(os.path.join(BUILD, INDEX)) as f:
            state = json.load(f)
    except (OSError, ValueError):
        state = {"run": None, "have": {}}  # a build from before this script: nothing is known
    if state["run"] != RUN:
        return {"run": RUN, "have": state["have"], "new": {}, "traces": traces}
    # What was compiled since the state was written fits this checkout.
    for m in want:
        if traces[m] and traces[m] != state["traces"].get(m):
            state["have"][m] = state["new"][m] = want[m]
    state["traces"] = traces
    return state


def save(state):
    os.makedirs(BUILD, exist_ok=True)
    with open(os.path.join(BUILD, INDEX), "w") as f:
        json.dump(state, f)


def api(path):
    return json.loads(subprocess.run(["gh", "api", path], check=True, capture_output=True, text=True).stdout)


def candidates(artifacts, runs, name, own):
    """The newest artifact called `name`* of each run in `runs` but `own`, newest first."""
    newest = {}
    for a in artifacts:
        run = (a.get("workflow_run") or {}).get("id")
        if a["name"].startswith(name) and not a["expired"] and run in runs and run != own:
            if run not in newest or a["created_at"] > newest[run]["created_at"]:
                newest[run] = a
    return sorted(newest.values(), key=lambda a: a["created_at"], reverse=True)


def fitting(index, want, have):
    """The modules of an artifact that this checkout needs."""
    return {m for m, h in index.items() if want.get(m) == h != have.get(m)}


def take(artifact, want, state):
    """Install the modules of an artifact that this checkout needs."""
    with tempfile.TemporaryDirectory(dir=os.path.dirname(BUILD)) as tmp:
        path = os.path.join(tmp, "a.zip")
        with open(path, "wb") as f:
            subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{artifact['id']}/zip"], check=True, stdout=f)
        with zipfile.ZipFile(path) as z:
            index = json.loads(z.read(INDEX))
            found = fitting(index, want, state["have"])
            if found:
                z.extract("modules.tar.zst", tmp)
                project_cache.install(os.path.join(tmp, "modules.tar.zst"), set(index) - found)
    for m in found:
        state["have"][m] = state["new"][m] = want[m]
        state["traces"][m] = trace(m)
    return found


def recent_candidates(runs):
    """Look one page further only if the first has too few eligible runs."""
    path = f"repos/{REPO}/actions/artifacts?per_page=100&page="
    artifacts = api(path + "1")["artifacts"]
    found = candidates(artifacts, runs, PREFIX, RUN)
    if len(found) < MOST and len(artifacts) == 100:
        # One run may have artifacts on both pages. Keep only its newest.
        found = candidates(artifacts + api(path + "2")["artifacts"], runs, PREFIX, RUN)
    return found[:MOST]


def get():
    want = wanted()
    state = load(want)
    missing = {m for m in want if want[m] != state["have"].get(m)}
    print(f">> {len(missing)} modules differ from the build here")
    since = (dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=HOURS)).strftime("%Y-%m-%dT%H:%M:%SZ")
    try:
        if missing:
            # Only runs of this event use the workflow and the sources of reviewed pull requests.
            runs = {r["id"] for r in api(f"repos/{REPO}/actions/workflows/ci.yml/runs?event=merge_group"
                                         f"&created=%3E%3D{since}&per_page=100")["workflow_runs"]}
            for a in recent_candidates(runs):
                found = take(a, want, state)
                missing -= found
                print(f">> {len(found)} modules from {a['workflow_run']['head_branch']}, {len(missing)} left")
                if not missing:
                    break
    except (subprocess.CalledProcessError, zipfile.BadZipFile, KeyError, ValueError) as e:
        print(f">> can't fetch modules, so lake build compiles them: {e}")
    save(state)


def ordered(imports, missing, seed):
    """Mix the long chains differently per run, then visit each target's missing imports first."""
    users = {m: [] for m in missing}
    for m in missing:
        for i in imports[m]:
            if i in users:
                users[i].append(m)
    height, todo = {}, sorted(missing)
    while todo:
        m = todo[-1]
        above = [u for u in users[m] if u not in height]
        if above:
            todo += above
        else:
            height[m] = 1 + max((height[u] for u in users[m]), default=0)
            todo.pop()
    mix = random.Random(seed)
    roots = sorted(sorted(missing), key=lambda m: -height[m] * (0.25 + mix.random()))
    # Depth first in source order. An explicit stack also works for very long chains.
    order, seen = [], set()
    for root in roots:
        stack = [(root, False)]
        while stack:
            m, ready = stack.pop()
            if ready:
                order.append(m)
            elif m not in seen:
                seen.add(m)
                stack.append((m, True))
                stack.extend((i, False) for i in reversed(imports[m]) if i in missing)
    return order


def order():
    from project_modules import checked

    want = wanted()
    state = load(want)
    missing = {m for m in want if want[m] != state["have"].get(m)}
    if missing:
        print("\n".join(checked(ordered(project_cache.extra.project(), missing, RUN))))


def record():
    want = wanted()
    state = load(want)
    state["have"] = {m: h for m, h in want.items() if state["traces"][m]}
    save(state)


def put(folder):
    want = wanted()
    state = load(want)
    save(state)
    new = state["new"]
    os.makedirs(folder, exist_ok=True)
    names = []
    for m in sorted(new):
        path = m.split(".")
        for tree in (("lib", "lean"), ("ir",)):
            where = os.path.join(BUILD, *tree, *path[:-1])
            if os.path.isdir(where):
                names += [os.path.relpath(os.path.join(where, n), BUILD) for n in os.listdir(where)
                          if n.split(".")[0] == path[-1] and not n.endswith(".setup.json")
                          and os.path.isfile(os.path.join(where, n))]
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
        f.write("\n".join(names))
        f.flush()
        subprocess.run(["bash", "-c", 'set -o pipefail; tar -cf - -C "$1" -T "$2" | zstd -q -T0 -3 -f -o "$3"',
                        "put", BUILD, f.name, os.path.join(folder, "modules.tar.zst")], check=True)
    with open(os.path.join(folder, INDEX), "w") as f:
        json.dump(new, f)
    print(f">> packed {len(new)} modules")


if __name__ == "__main__":
    if sys.argv[1:] == ["get"]:
        get()
    elif sys.argv[1:] == ["order"]:
        order()
    elif sys.argv[1:] == ["record"]:
        record()
    elif len(sys.argv) == 3 and sys.argv[1] == "put":
        put(sys.argv[2])
    else:
        sys.exit(__doc__)
