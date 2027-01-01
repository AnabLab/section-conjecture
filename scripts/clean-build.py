"""One build job of the clean build. See clean-build.md.

Only the output of this workflow is ever reused here. clean-lane.py chooses an earlier
clean build to start from, and checks and publishes the result.
"""
import datetime as dt
import graphlib
import heapq
import importlib.util
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import zipfile

BUILD = Path(".lake/build")
STAGE = Path("clean-checkpoint")
WAVES = 12
WORKERS = 2
COMPILERS = 2  # at a time on one runner, LEAN_NUM_THREADS in the workflow
BUDGET = 4500  # estimated seconds for one batch
GUESS = 10  # seconds for a module that clean-build-times.txt doesn't list
GIB = 1 << 30
POLL_SECONDS = 300
# After a change of these, nothing is reused. The patches for TauCeti and Stacks mostly add modules
# that the project doesn't use yet. If one changes a module in use, Lake notices it and the job fails.
OUTSIDE = ["lean-toolchain", "lakefile.lean", "lake-manifest.json", "scripts/patch-oai-deps.sh"]
_spec = importlib.util.spec_from_file_location("project_cache", Path(__file__).with_name("project-cache.py"))
cache = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(cache)
cache.RELEASE = "clean-builds"  # the same format as project-builds


def report(message):
    print(message, flush=True)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
        print(message, end="\n\n", file=summary)


def measured():
    """Seconds of the slow modules, from the logs of a whole build (clean-lane.py times)."""
    lines = Path(__file__).with_name("clean-build-times.txt").read_text().splitlines()
    return {m: int(seconds) for seconds, m in (line.split() for line in lines if line[:1] != "#")}


def plan(imports, seconds, reused=frozenset(), budget=BUDGET):
    """The modules to compile, as disjoint batches of about `budget` seconds. What is left, or
    everything if that is little, goes to the last job. A module goes to the worker that has its
    unfinished imports. If several workers have them, it waits for the next wave."""
    todo = imports.keys() - reused
    graph = {m: set(imports[m]) & todo for m in todo}
    users, height = {m: [] for m in graph}, {}
    for m, deps in graph.items():
        for p in deps:
            users[p].append(m)
    for m in reversed(list(graphlib.TopologicalSorter(graph).static_order())):
        height[m] = seconds.get(m, GUESS) + max((height[u] for u in users[m]), default=0)
    left = {m: len(deps) for m, deps in graph.items()}
    # Start the longest remaining chains first.
    ready = [(-height[m], m) for m in graph if not left[m]]
    heapq.heapify(ready)
    rest = sum(seconds.get(m, GUESS) for m in graph) / COMPILERS
    result, done = {}, set()
    for wave in range(1, WAVES + 1):
        load, batches = [0] * WORKERS, [[] for _ in range(WORKERS)]
        own, owners, later = [[] for _ in range(WORKERS)], {}, []
        little = rest <= budget  # a wave has about 8 minutes of overhead, so one job does the rest
        while not little:
            free = [s for s in range(WORKERS) if load[s] < budget and (own[s] or ready)]
            if not free:
                break
            slot = min(free, key=load.__getitem__)
            m = heapq.heappop(own[slot] or ready)[1]
            batches[slot].append(m)
            load[slot] += seconds.get(m, GUESS) / COMPILERS
            for u in users[m]:
                left[u] -= 1
                owners.setdefault(u, set()).add(slot)
                if not left[u]:
                    heapq.heappush(own[slot] if owners[u] == {slot} else later, (-height[u], u))
        for slot, batch in enumerate(batches):
            result[f"wave{wave}-{slot}"] = batch
            done.update(batch)
        rest -= sum(load)
        ready += itertools.chain(later, *own)
        heapq.heapify(ready)
    result["finish-0"] = sorted(graph.keys() - done)
    return result


def unchanged(imports, commit):
    """The modules that are the same in this commit, together with everything that they import."""
    if cache.git("diff", "--name-only", commit, "--", *OUTSIDE):
        return set()
    # Compare the two source trees. NUL delimiters preserve non-ASCII module names.
    names = cache.git("diff", "--name-only", "-z", "--no-renames", commit, "HEAD", "--",
                      "SectionConjecture", "SectionConjecture.lean")
    changed = {f[:-5].replace("/", ".") for f in names.split("\0") if f.endswith(".lean")}
    return imports.keys() - cache.affected(imports, changed)


def work(base):
    """What this run reuses from the clean build `base` (a commit and a digest), and its batches."""
    import project_modules

    imports = cache.extra.project()
    if set(imports) != set(project_modules.all_modules()) | {"SectionConjecture"}:
        raise ValueError("Project inventories disagree")
    reused = unchanged(imports, base.split()[0]) if base else set()
    return reused, plan(imports, measured(), reused)


def paths(modules):
    """Lake module products only. Never ship setup JSON or directories."""
    allowed, required = set(), set()
    for m in modules:
        stem = m.replace(".", "/")
        lib = "lib/lean/" + stem
        required.update([lib + ".trace", lib + ".olean", lib + ".ilean", "ir/" + stem + ".c"])
        allowed.add(lib + ".trace")
        extensions = (".olean", ".ilean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
        for name in [lib + ext for ext in extensions] + ["ir/" + stem + ".c"]:
            allowed.update([name, name + ".hash"])
    return allowed, required


def validate(sizes, modules):
    allowed, required = paths(modules)
    if not required <= sizes.keys() <= allowed or any(not 0 <= n <= GIB for n in sizes.values()):
        raise ValueError("Unexpected or missing checkpoint files")
    if sum(sizes.values()) > 24 * GIB:
        raise ValueError("Oversized checkpoint")


def members(archive, digest, modules):
    """Each file of a checkpoint as (name, size, open file), after a check of the whole archive."""
    if "sha256:" + cache.digest(archive) != digest:
        raise ValueError("Checkpoint digest mismatch")
    with zipfile.ZipFile(archive) as z:
        sizes = {}
        for item in z.infolist():
            name = item.orig_filename  # Validate the whole name, before any truncation at NUL.
            if name in sizes or not stat.S_ISREG(item.external_attr >> 16):
                raise ValueError("Expected distinct regular files")
            sizes[name] = item.file_size
        validate(sizes, modules)
        for name, size in sizes.items():
            with z.open(name) as src:
                yield name, size, src


def unpacked(*parts):
    """Each file of a .tar.zst as (name, size, open file)."""
    with subprocess.Popen(["bash", "-o", "pipefail", "-c", 'cat "$@" | zstd -qdc', "_", *map(str, parts)],
                          stdout=subprocess.PIPE) as pipe:
        with tarfile.open(fileobj=pipe.stdout, mode="r|") as tar:
            for item in tar:
                if item.isfile():
                    yield item.name, item.size, tar.extractfile(item)
                elif not item.isdir():
                    raise ValueError("Expected regular files")
        while pipe.stdout.read(1 << 20):  # the padding
            pass
    if pipe.returncode:
        raise ValueError("Damaged archive")


def reusable(modules):
    """The files of these modules in the clean build that this run starts from."""
    if not modules:
        return
    commit, digest = os.environ["BASE"].split()
    allowed = paths(modules)[0]
    with tempfile.TemporaryDirectory(dir=".lake") as temp:
        archive = os.path.join(temp, "base")
        cache.download(commit, cache.assets(), archive)
        if cache.digest(archive + ".parts") != digest:
            raise ValueError("Base digest mismatch")
        for name, size, src in unpacked(archive):
            if name in allowed:
                yield name, size, src
    report(f"Reused {len(modules)} modules of the clean build of {commit}.")


def api(path, output=subprocess.PIPE):
    result = subprocess.run(["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/{path}"],
                            stdout=output, check=True, timeout=30 if output == subprocess.PIPE else 300)
    if output == subprocess.PIPE:
        return json.loads(result.stdout)


def artifact_api(path, destination=None):
    for attempt in range(4):
        try:
            if destination is None:
                return api(path)
            with destination.open("wb") as out:
                return api(path, out)
        except (subprocess.SubprocessError, json.JSONDecodeError):
            if attempt == 3:
                raise
            print(f"Artifact request failed. Retry {attempt + 1} of 3.", flush=True)
            time.sleep(5 * (attempt + 1))


def queue_first():
    now = dt.datetime.now(dt.timezone.utc)
    cutoff = now - dt.timedelta(minutes=5)

    def old(item):
        return dt.datetime.fromisoformat(item["created_at"].replace("Z", "+00:00")) < cutoff

    def older_runs(status):
        runs = api(f"runs?event=merge_group&status={status}&per_page=100")
        if runs["total_count"] > len(runs["workflow_runs"]):
            sys.exit("Merge queue busy. Re-run failed jobs later.")
        return [run["id"] for run in runs["workflow_runs"] if old(run)]

    try:
        if older_runs("queued"):
            sys.exit("Merge group queued for over five minutes. Re-run failed jobs later.")
        runs = older_runs("in_progress")
        if not runs:
            return
        # Rotate through active runs and offset the two workers to share the API quota.
        window = int(now.timestamp()) // POLL_SECONDS + int(os.environ.get("SLOT", "0"))
        start = 5 * window % len(runs)
        for run in (runs[start:] + runs[:start])[:5]:
            jobs = api(f"runs/{run}/jobs?per_page=100")
            if jobs["total_count"] > len(jobs["jobs"]) or any(
                j["status"] == "queued" and old(j) for j in jobs["jobs"]
            ):
                sys.exit("A merge group is waiting for a runner. Re-run failed jobs later.")
    except (subprocess.SubprocessError, json.JSONDecodeError):
        print("Merge queue poll failed. Continuing until the next poll.", flush=True)


def checkpoint(job, result, assets):
    """Bind one batch to its producing job, including successful siblings on retry."""
    outputs = result.get("outputs", {})
    ident, digest = outputs.get("artifact", ""), outputs.get("digest", "").removeprefix("sha256:")
    if (result.get("result") != "success" or not re.fullmatch("[1-9][0-9]*", ident)
            or not re.fullmatch("[a-f0-9]{64}", digest)):
        raise ValueError(f"Missing checkpoint outputs for {job}")
    a = assets.get(int(ident))
    if not a or a["expired"]:
        raise ValueError("Missing or expired checkpoint. Start a new run.")
    source = a["workflow_run"]
    key, _, number = a["name"].rpartition("-")
    if (source["id"] != int(os.environ["GITHUB_RUN_ID"]) or source["head_branch"] != "main"
            or source["head_sha"] != os.environ["GITHUB_SHA"] or key != job
            or not re.fullmatch("[1-9][0-9]*", number) or int(number) > int(os.environ["GITHUB_RUN_ATTEMPT"])):
        raise ValueError("Wrong checkpoint source")
    if a["digest"] != "sha256:" + digest:
        raise ValueError("Checkpoint digest differs from the job output")
    return a


def saved(batches):
    """The files that these batches of this run have saved."""
    if not batches:
        return
    checked = time.monotonic()
    run = int(os.environ["GITHUB_RUN_ID"])
    assets = artifact_api(f"runs/{run}/artifacts?per_page=100")
    if assets["total_count"] != len(assets["artifacts"]):
        raise ValueError("Too many artifacts. Start a new run.")
    needs = json.loads(os.environ["CHECKPOINTS"])
    by_id = {a["id"]: a for a in assets["artifacts"]}
    total = 0
    with tempfile.TemporaryDirectory(dir=".lake") as temp:
        archive = Path(temp, "checkpoint.zip")
        for key, modules in batches.items():
            if time.monotonic() - checked >= POLL_SECONDS:
                queue_first()
                checked = time.monotonic()
            job = "finish" if key == "finish-0" else key
            a = checkpoint(job, needs.get(job, {}), by_id)
            if not 0 < a["size_in_bytes"] <= 6 * GIB:
                raise ValueError("Unexpected checkpoint size")
            print(f"Restoring {key}, artifact {a['id']}, {a['size_in_bytes']} bytes", flush=True)
            artifact_api(f"artifacts/{int(a['id'])}/zip", archive)
            if archive.stat().st_size != a["size_in_bytes"]:
                raise ValueError("Checkpoint size mismatch")
            yield from members(archive, a["digest"], modules)
            total += a["size_in_bytes"]
    report(f"Restored {len(batches)} checkpoints, {total:,} bytes compressed.")


def prepare(previous, reused):
    """Install the reused modules and all earlier waves into a fresh, disposable runner."""
    if BUILD.exists() or BUILD.is_symlink():
        raise ValueError("Expected an empty project build")
    if not previous and not reused:
        return
    with tempfile.TemporaryDirectory(dir=".lake") as temp:
        folder = Path(temp, "build")
        for name, _, src in itertools.chain(reusable(reused), saved(previous)):
            target = folder / name
            target.parent.mkdir(exist_ok=True, parents=True)
            with target.open("xb") as out:
                shutil.copyfileobj(src, out)
        folder.rename(BUILD)


def monitored(command):
    queue_first()
    env = {k: v for k, v in os.environ.items() if k not in ("GH_TOKEN", "GITHUB_TOKEN")}
    with subprocess.Popen(command, env=env, start_new_session=True) as child:
        try:
            while True:
                try:
                    if child.wait(timeout=POLL_SECONDS):
                        sys.exit(f"{command[0]} failed")
                    return
                except subprocess.TimeoutExpired:
                    queue_first()
        finally:
            if child.poll() is None:
                os.killpg(child.pid, signal.SIGTERM)
                try:
                    child.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(child.pid, signal.SIGKILL)


def collect(modules):
    sizes = {}
    for name in sorted(paths(modules)[0]):
        file = BUILD / name
        if file.exists():
            if not file.is_file() or file.resolve() != file.absolute():
                raise ValueError(f"Expected a regular file: {name}")
            sizes[name] = file.stat().st_size
    validate(sizes, modules)
    report(f"{len(modules)} modules, {len(sizes)} files, {sum(sizes.values()):,} bytes unpacked.")
    for name in sizes:
        target = STAGE / name
        target.parent.mkdir(parents=True, exist_ok=True)
        os.link(BUILD / name, target)
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        print(f"saved={'true' if modules else 'false'}", file=output)


def execute(batches, reused, wave, slot, setup):
    key = wave + "-" + slot
    targets, final = batches[key], wave == "finish"
    if not targets and not final:
        report(f"{key} has no assigned work.")
        return
    if setup:
        monitored(["bash", "-eo", "pipefail", "-c", sys.stdin.read()])
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("active=true", file=output)
        return
    previous = {}
    for k, names in batches.items():
        if k.split("-")[0] == wave:
            break
        if names:
            previous[k] = names
    prepare(previous, reused)
    start, started_ns = time.monotonic(), time.time_ns()
    # '+' selects a module even when its name also names the entire library. The last job
    # builds without targets, so Lake itself says that nothing is missing.
    monitored(["lake", "build", *([] if final else ["+" + m for m in targets])])
    rebuilt = [m for batch in (sorted(reused), *previous.values()) for m in batch
               if (BUILD / "lib/lean" / (m.replace(".", "/") + ".trace")).stat().st_mtime_ns > started_ns]
    report(f"{key} build: {time.monotonic() - start:.1f} seconds. Rebuilt {len(rebuilt)} earlier modules.")
    if rebuilt:
        sys.exit("Lake rebuilt earlier modules. If a dependency has changed, start a cold build. "
                 "Among them: " + ", ".join(rebuilt[:5]))
    collect(targets)


if __name__ == "__main__":
    reused, batches = work(os.environ["BASE"])
    job = os.environ["GITHUB_JOB"]
    wave, slot = ("finish", "0") if job == "finish" else job.split("-")
    os.environ["SLOT"] = slot
    execute(batches, reused, wave, slot, sys.argv[1:] == ["setup"])
