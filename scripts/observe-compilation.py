"""Compare ordinary elaboration with the notation-only compiler on a small main sample."""
import hashlib
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


def select(graph, paths, seed, per_group=12):
    """Use only roots with no project imports. Include files using local syntax."""
    groups = [[], []]
    for name, path in paths.items():
        if any(dep in graph for dep in graph[name]):
            continue
        notation = re.search(r"\b(notation|infix[lr]?|prefix|postfix)\b", path.read_text())
        groups[bool(notation)].append(path)
    return [p for group in groups for p in sorted(
        group, key=lambda p: hashlib.sha256(f"{seed}/{p}".encode()).digest())[:per_group]]


def check(path, plugin=None):
    args = ["lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    if plugin:
        args.append("--plugin=" + str(plugin))
    with tempfile.TemporaryFile() as log:
        try:
            result = subprocess.run([*args, path], timeout=180, stdout=log, stderr=subprocess.STDOUT)
        except subprocess.TimeoutExpired:
            return "timeout"
        log.seek(0)
        if plugin and not any(line.strip() == b"ObserveCompilation active" for line in log):
            return "no plugin"
        if result.returncode not in (0, 1):
            return "interrupted"
        return "passed" if result.returncode == 0 else "error"


def compare(paths, plugin):
    groups = {k: [] for k in ("both passed", "ordinary check failed", "observed error", "inconclusive")}
    for path in paths:
        if check(path) != "passed":
            key = "ordinary check failed"
        else:
            result = check(path, plugin)
            key = {"passed": "both passed", "error": "observed error"}.get(result, "inconclusive")
        groups[key].append(path)
    return groups


def main():
    import project_modules

    graph = runpy.run_path("scripts/extra-cache.py")["project"]()
    paths = {m: Path(*m.split(".")).with_suffix(".lean") for m in project_modules.all_modules()}
    seed = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    chosen = select(graph, paths, seed)
    if not chosen or Path(".lake/build").exists():
        raise ValueError("Expected a nonempty sample and no project build outputs")
    with tempfile.TemporaryDirectory() as tmp:
        plugin = Path(tmp).resolve() / "ObserveCompilation.so"
        source = plugin.with_suffix(".c")
        subprocess.run(["lean", "-j2", "--root=scripts", "-c", source,
                        "scripts/ObserveCompilation.lean"], check=True)
        subprocess.run(["leanc", "-shared", "-fPIC", "-DLEAN_EXPORTING", "-o", plugin, source],
                       check=True)
        groups = compare(chosen, plugin)
    for key, files in groups.items():
        print(key, len(files))
        for path in files:
            print(path)
    if not groups["both passed"] and not groups["observed error"]:
        raise SystemExit("No completed comparisons")


if __name__ == "__main__":
    main()
