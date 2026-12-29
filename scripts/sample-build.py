"""Measure one clean project build on a bounded sample. No files are published."""
import hashlib
import os
from pathlib import Path
import runpy
import subprocess
import time


def sample(graph, sizes, count):
    """Mix short and long sources. Charge every project import against the same budget."""
    ordered = sorted(graph, key=lambda m: (sizes[m], m))
    if not 0 < count <= len(ordered):
        raise ValueError("Invalid sample size")
    # Stride across size quartiles. Shuffle within each one reproducibly.
    buckets = [[] for _ in range(4)]
    for i, name in enumerate(ordered):
        buckets[i * 4 // len(ordered)].append(name)
    for bucket in buckets:
        bucket.sort(key=lambda m: hashlib.sha256(m.encode()).digest())
    result = set()
    while any(buckets):
        for bucket in buckets:
            if not bucket:
                continue
            pending, added = [bucket.pop()], set()
            while pending and len(result) + len(added) <= count:
                name = pending.pop()
                if name in graph and name not in result and name not in added:
                    added.add(name)
                    pending.extend(graph[name])
            if len(result) + len(added) <= count:
                result.update(added)
            if len(result) == count:
                return sorted(result)
    raise ValueError("Could not fill the sample")


def measure(names):
    root = Path(".lake/build")
    if root.exists() or root.is_symlink():
        raise ValueError("Expected a fresh project build directory")
    start = time.monotonic()
    subprocess.run(["lake", "build", *names], check=True)
    elapsed = time.monotonic() - start
    out = root / "lib/lean"
    actual = {".".join(p.relative_to(out).with_suffix("").parts)
              for p in out.rglob("*.olean") if p.is_file() and not p.is_symlink()}
    if actual != set(names):
        raise ValueError(f"Unexpected sample, {len(actual - set(names))} extra, "
                         f"{len(set(names) - actual)} missing")
    return elapsed


def main():
    import project_modules

    graph = runpy.run_path("scripts/extra-cache.py")["project"]()
    modules = project_modules.all_modules()
    if set(graph) != set(modules) | {"SectionConjecture"}:
        raise ValueError("Inconsistent project module lists")
    sizes = {m: Path(*m.split(".")).with_suffix(".lean").stat().st_size for m in graph}
    names = sample(graph, sizes, 200)
    print(f"Measuring {len(names)} of {len(graph)} modules, including project imports", flush=True)
    seconds = measure(names)
    mean = seconds / len(names)
    report = (f"**{len(names)} project modules** in {seconds:.1f} wall seconds "
              f"({mean:.2f} s per module). At that throughput, {len(graph)} modules "
              f"would take {mean * len(graph) / 3600:.1f} hours on one runner.\n\n"
              "This excludes dependency setup. Source length approximates cost. "
              "The import budget favors shallow modules. See the Lake log for individual times.")
    print(report)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
        print(report, file=summary)


if __name__ == "__main__":
    main()
