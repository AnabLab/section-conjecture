"""One job of the manual project build rehearsal. See clean-build.md."""
import datetime as dt
import graphlib
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
import zipfile

BUILD = Path(".lake/build")
STAGE = Path("clean-checkpoint")
WAVES = 10
GIB = 1 << 30
POLL_SECONDS = 300


def report(message):
    print(message, flush=True)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
        print(message, end="\n\n", file=summary)


def plan(imports, budget=1650):
    """Two disjoint batches per wave. Defer joins until both sides have checkpoints."""
    graph = {m: set(deps) & imports.keys() for m, deps in imports.items()}
    order = list(graphlib.TopologicalSorter(graph).static_order())
    depth, height = {}, dict.fromkeys(graph, 0)
    for m in order:
        depth[m] = 1 + max((depth[p] for p in graph[m]), default=-1)
    for m in reversed(order):
        for p in graph[m]:
            height[p] = max(height[p], 1 + height[m])
    # Start the longest remaining chains first. Deep modules cost more in the pilot logs.
    order.sort(key=lambda m: (-height[m], m))
    result, done = {}, set()
    for wave in range(1, WAVES + 1):
        costs, owner = [0, 0], {}
        for m in order:
            if m in done:
                continue
            needs = graph[m] - done
            if not needs <= owner.keys():
                continue
            slots = {owner[p] for p in needs}
            if len(slots) > 1:
                continue
            slot = slots.pop() if slots else costs.index(min(costs))
            weight = 1 if depth[m] <= 15 else 2 if depth[m] < 100 else 4
            if costs[slot] + weight <= budget:
                costs[slot] += weight
                owner[m] = slot
        for slot in range(2):
            result[f"wave{wave}-{slot}"] = [m for m in owner if owner[m] == slot]
        done.update(owner)
    # One untargeted build also compiles any remaining tail.
    result["finish-0"] = sorted(graph)
    return result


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


def restore(archive, digest, modules, folder):
    sha = hashlib.sha256()
    with open(archive, "rb") as f:
        while chunk := f.read(1024 * 1024):
            sha.update(chunk)
    if "sha256:" + sha.hexdigest() != digest:
        raise ValueError("Checkpoint digest mismatch")
    with zipfile.ZipFile(archive) as z:
        sizes = {}
        for item in z.infolist():
            name = item.orig_filename  # Validate the whole name, before any truncation at NUL.
            if name in sizes or not stat.S_ISREG(item.external_attr >> 16):
                raise ValueError("Expected distinct regular files")
            sizes[name] = item.file_size
        validate(sizes, modules)
        for name in sizes:
            target = folder / name
            target.parent.mkdir(exist_ok=True, parents=True)
            with z.open(name) as src, target.open("xb") as out:
                shutil.copyfileobj(src, out)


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


def checkpoints(artifacts, run, attempt, sha):
    """Latest eligible attempt for each batch in this run, including successful siblings on retry."""
    found = {}
    for a in artifacts:
        key, _, number = a["name"].rpartition("-")
        if not number.isdecimal() or not 1 <= int(number) <= attempt:
            continue
        source = a["workflow_run"]
        if (source["id"], source["head_branch"], source["head_sha"]) != (run, "main", sha):
            raise ValueError("Wrong checkpoint source")
        if key not in found or int(number) > found[key][0]:
            found[key] = int(number), a
    return {k: a for k, (_, a) in found.items() if not a["expired"]}


def prepare(previous):
    """Install all earlier waves together into a fresh, disposable runner."""
    if BUILD.exists() or BUILD.is_symlink():
        raise ValueError("Expected an empty project build")
    if not previous:
        return
    checked = time.monotonic()
    run, attempt = int(os.environ["GITHUB_RUN_ID"]), int(os.environ["GITHUB_RUN_ATTEMPT"])
    assets = artifact_api(f"runs/{run}/artifacts?per_page=100")
    if assets["total_count"] != len(assets["artifacts"]):
        raise ValueError("Too many artifacts. Start a new rehearsal.")
    found = checkpoints(assets["artifacts"], run, attempt, os.environ["GITHUB_SHA"])
    if not previous.keys() <= found.keys():
        raise ValueError("Missing or expired checkpoint. Start a new rehearsal.")
    total = 0
    with tempfile.TemporaryDirectory(dir=".lake") as temp:
        folder, archive = Path(temp, "build"), Path(temp, "checkpoint.zip")
        for key, modules in previous.items():
            if time.monotonic() - checked >= POLL_SECONDS:
                queue_first()
                checked = time.monotonic()
            a = found[key]
            if not 0 < a["size_in_bytes"] <= 6 * GIB:
                raise ValueError("Unexpected checkpoint size")
            print(f"Restoring {key}, artifact {a['id']}, {a['size_in_bytes']} bytes", flush=True)
            artifact_api(f"artifacts/{int(a['id'])}/zip", archive)
            if archive.stat().st_size != a["size_in_bytes"]:
                raise ValueError("Checkpoint size mismatch")
            restore(archive, a["digest"], modules, folder)
            total += a["size_in_bytes"]
        folder.rename(BUILD)
    report(f"Restored {len(previous)} checkpoints, {total:,} bytes compressed.")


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


def collect(modules, final):
    sizes = {}
    for name in sorted(paths(modules)[0]):
        file = BUILD / name
        if file.exists():
            if not file.is_file() or file.resolve() != file.absolute():
                raise ValueError(f"Expected a regular file: {name}")
            sizes[name] = file.stat().st_size
    validate(sizes, modules)
    report(f"{len(modules)} modules, {len(sizes)} files, {sum(sizes.values()):,} bytes unpacked.")
    if final:
        # Measure the standard archive without publishing or retaining it.
        out = subprocess.check_output(["bash", "-o", "pipefail", "-c",
            "tar -cf - -C .lake/build --null -T - | zstd -q -T2 -3 | wc -c"],
            input=b"".join(os.fsencode(n) + b"\0" for n in sizes))
        report(f"Complete project archive: {int(out):,} bytes.")
    else:
        STAGE.mkdir()
        for name in sizes:
            target = STAGE / name
            target.parent.mkdir(parents=True, exist_ok=True)
            os.link(BUILD / name, target)


def execute(batches, wave, slot, setup):
    key = wave + "-" + slot
    targets = batches[key]
    if not targets:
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
    prepare(previous)
    final = key == "finish-0"
    start, started_ns = time.monotonic(), time.time_ns()
    # '+' selects a module even when its name also names the entire library.
    names = [] if final else ["+" + m for m in targets]
    monitored(["lake", "build", *names])
    rebuilt = [m for batch in previous.values() for m in batch
               if (BUILD / "lib/lean" / (m.replace(".", "/") + ".trace")).stat().st_mtime_ns > started_ns]
    report(f"{key} build: {time.monotonic() - start:.1f} seconds. Rebuilt {len(rebuilt)} earlier modules.")
    if rebuilt:
        sys.exit("Lake rebuilt earlier modules including " + ", ".join(rebuilt[:5]))
    collect(targets, final)


if __name__ == "__main__":
    import project_modules

    if os.environ.get("GITHUB_EVENT_NAME") != "workflow_dispatch":
        sys.exit("Dispatch the rehearsal manually.")
    modules = project_modules.all_modules()
    graph = runpy.run_path("scripts/extra-cache.py")["project"]()
    if set(graph) != set(modules) | {"SectionConjecture"}:
        raise ValueError("Project inventories disagree")
    execute(plan(graph), os.environ["GITHUB_JOB"], os.environ["SLOT"], sys.argv[1:] == ["setup"])
