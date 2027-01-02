"""Manual paired sample from protected main. See observe-history.md."""
from collections import Counter, defaultdict
import contextlib
import html
import importlib.util
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PINS = {"lean-toolchain", "lakefile.lean", "lake-manifest.json", "scripts/patch-oai-deps.sh",
        "scripts/TauCeti-compat.patch"}
STACKS = {"scripts/Stacks-compat.patch", "scripts/Stacks-sources.txt"}


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


observer, cache = load("observe-compilation"), load("project-cache")


def read_list(lines):
    builds, groups, build = {}, defaultdict(list), None
    for line in lines:
        if not line or line.startswith("#"):
            continue
        if line.startswith("build "):
            _, build, digest, *sizes = line.split()
            if build in builds or not re.fullmatch("[0-9a-f]{64}", digest) or not sizes:
                raise ValueError("Invalid build entry")
            builds[build] = digest, list(map(int, sizes))
            continue
        number, merge, path = line.split()
        if not build or not re.fullmatch(r"SectionConjecture(?:/[^\W\d]\w*)+\.lean", path):
            raise ValueError(f"Invalid file {path}")
        groups[build, number, merge].append(path)
    return builds, groups


def changed(a, b):
    return set(cache.git("diff", "--name-only", "--no-renames", a, b, "--").splitlines())


def project(paths):
    return {f[:-5].replace("/", ".") for f in paths
            if f.endswith(".lean") and (f.startswith("SectionConjecture/") or f == "SectionConjecture.lean")}


def verify(builds, groups):
    # Never take a revision, a file name or a script from a pull request head.
    history = set(cache.git("rev-list", "--first-parent", "HEAD").splitlines())
    if not builds or not set(builds) <= history or not all(m in history for _, _, m in groups):
        raise ValueError("Expected all revisions on the first-parent history of main")
    if changed(next(iter(builds)), "HEAD").intersection(STACKS):
        raise ValueError("Stacks inputs changed since the newest build")
    sizes = Counter()
    seen = set()
    current = cache.extra.project()
    for build in builds:
        graph = current.copy()
        diff = changed(build, "HEAD")
        # The Stacks additions between these builds extend the same dependency pin.
        if diff.intersection(PINS):
            raise ValueError("Dependency pins changed since the sample")
        for m in project(diff):
            path = m.replace(".", "/") + ".lean"
            if cache.git("ls-tree", build, "--", path):
                graph[m] = cache.extra.imports(cache.git("show", f"{build}:{path}"))
            else:
                graph.pop(m, None)
        for (anchor, number, merge), files in groups.items():
            if anchor != build:
                continue
            targets = project(files)
            if number in seen or len(targets) != len(files) or not targets <= graph.keys():
                raise ValueError("Duplicate group, missing file or duplicate file")
            seen.add(number)
            if number != "sample":
                subject = cache.git("show", "-s", "--format=%s", merge).strip()
                if not number.isdecimal() or not subject.endswith(f"(#{number})"):
                    raise ValueError("Wrong merge for pull request")
                if targets != project(changed(merge + "^1", merge)):
                    raise ValueError(f"Wrong file list for {number}")
            delta = changed(merge, build)
            if delta.intersection(PINS | STACKS) or targets.intersection(cache.affected(graph, project(delta))):
                raise ValueError(f"Build inputs differ for {number}")
            sizes["sample" if number == "sample" else "pulls"] += len(files)
    if len(seen) != 31 or sizes != {"sample": 50, "pulls": 86}:
        raise ValueError("Incomplete fixed sample")


@contextlib.contextmanager
def snapshot(build, pin):
    # Isolate each build from the checkout's compiled modules and the previous build.
    digest, sizes = pin
    parts = {f"{build}{cache.SUFFIX}.part{i:02}": size for i, size in enumerate(sizes)}
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        archive = work / "build.tar.zst"
        cache.download(build, parts, str(archive))
        if cache.digest(str(archive) + ".parts") != digest:
            raise ValueError("Unexpected build manifest")
        subprocess.run(["tar", "--zstd", "-xf", archive, "-C", work], check=True)
        archive.unlink()
        (work / "scripts").mkdir()
        shutil.copyfile(ROOT / "ObserveCompilation.lean", work / "scripts/ObserveCompilation.lean")
        shutil.copyfile(ROOT.parent / "lean-toolchain", work / "lean-toolchain")
        original = os.environ["LEAN_PATH"]
        deps = Path(".lake/packages").resolve()
        imports = [Path(p).resolve() for p in original.split(os.pathsep) if p]
        paths = [work / "lib/lean", *(p for p in imports if p.is_relative_to(deps))]
        try:
            os.environ["LEAN_PATH"] = os.pathsep.join(map(str, paths))
            with contextlib.chdir(work):
                yield
        finally:
            os.environ["LEAN_PATH"] = original


def classify(ordinary, observed):
    if ordinary != "passed":
        return "not measured"
    if observed.startswith("review "):
        return "review"
    if observed in observer.ERRORS.values():
        return "observer disagreed"
    return "passed" if observed == "passed" else "not measured"


def report(results, sample):
    statuses = ["passed", "review", "not measured", "observer disagreed"]
    counts, reasons = Counter(), Counter()
    units = "files" if sample else "merges"
    title = "Original sample" if sample else "Proof-only merges"
    rows = []
    for key, files in results.items():
        status = max((r[0] for r in files), key=statuses.index)
        counts[status] += 1
        found = []
        if status == "review":
            found = sorted({reason for _, pair in files for reason in pair[True].get("reviews", ())})
        reasons.update(found)
        if not sample:
            rows.append(f"| {key} | {len(files)} | {status} | {escape(', '.join(found))} |")
    total = len(results)
    lines = [f"## {title}", "",
             f"**Review requested for {counts['review']} of {total} {units} ({counts['review']/total:.1%}).**",
             "", f"{counts['passed']} of {total} {units} passed without human review.",
             "", " · ".join(f"{k} {counts[k]}" for k in statuses), "",
             "**Review** means the check does not recognize a construct. "
             "**Observer disagreed** means ordinary Lean passed and the observer reported a parse, import "
             "or elaboration error. **Not measured** means the comparison was incomplete. "
             "These labels imply no fault in the contribution.",
             "", f"Review reasons by number of {units} (each reason once per unit)", ""]
    lines += [f"- {n} × {escape(k)}" for k, n in reasons.most_common()] or ["None"]
    lines += ["", "| Process | Runs | Wall s | User s | System s | Peak KiB | Major faults |",
              "|---|---:|---:|---:|---:|---:|---:|"]
    pairs = [p for entries in results.values() for _, p in entries]
    for observed, name in enumerate(["Ordinary", "Observed"]):
        stats = [pair[observed] for pair in pairs if "wall" in pair[observed]]
        if stats:
            wall, user, system, faults = (sum(s[k] for s in stats) for k in ("wall", "user", "system", "faults"))
            peak = max(s["rss"] for s in stats)
            lines.append(f"| {name} | {len(stats)} | {wall:.1f} | {user:.1f} | {system:.1f} | {peak} | {faults} |")
    lines += ["", "Observed phase totals in seconds (inspection is part of commands)", ""]
    for phase in ("imports", "inspection", "commands"):
        values = [p[True][phase] for p in pairs if phase in p[True]]
        lines.append(f"- {phase} {sum(values)/1000:.2f} s over {len(values)} runs")
    differences = [p[True]["wall"] - p[False]["wall"] for entries in results.values()
                   for status, p in entries if status == "passed" and all("wall" in run for run in p.values())]
    if differences:
        lines += ["", f"Median extra wall time on paired passes {statistics.median(differences):+.2f} s."]
    if rows:
        lines += ["", "| PR | Files | Result | Review reasons |", "|---|---:|---|---|", *rows]
    return "\n".join(lines), counts


def escape(reason):
    return html.escape(reason).replace("|", "&#124;").replace("\n", " ")


def main(sample):
    builds, groups = read_list((ROOT / "observer-files.txt").read_text().splitlines())
    deadline = time.monotonic() + 275 * 60
    results = defaultdict(list)
    batches = defaultdict(list)
    for (build, number, merge), files in groups.items():
        if (number == "sample") == sample:
            for f in files:
                key = f if sample else number
                batches[build].append((key, len(results[key]), merge, f))
                results[key].append(("not measured", {True: {}, False: {}}))
    first = False
    try:
        verify(builds, groups)
        for build, batch in batches.items():
            print("Build", build, flush=True)
            with snapshot(build, builds[build]):
                for key, index, merge, f in batch:
                    print("Group", key, merge, flush=True)
                    path = Path(f)
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(subprocess.check_output(["git", "-C", ROOT.parent, "show", f"{merge}:{f}"]))
                    stats = {True: {}, False: {}}
                    pair = {b: observer.measure(path, b, deadline, stats[b]) for b in (first, not first)}
                    results[key][index] = (classify(pair[False], pair[True]), stats)
                    first = not first
    finally:
        body, counts = report(results, sample)
        print(body, flush=True)
        if "GITHUB_STEP_SUMMARY" in os.environ:
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as stream:
                print(body, file=stream)
    if counts["observer disagreed"]:
        reviewed = sum(1 for files in results.values() for status, pair in files
                       if status == "observer disagreed" and pair[True].get("reviews"))
        note = f" The log records earlier review lines for {reviewed} of those files." if reviewed else ""
        sys.exit("The observer disagreed with ordinary Lean." + note + " See the job summary.")
    if counts["not measured"]:
        sys.exit("Incomplete sample. See the job summary.")


if __name__ == "__main__":
    main({"0": True, "1": False}[sys.argv[1]])
