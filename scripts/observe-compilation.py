"""Manual main-only comparison. Both processes read the ordinary imports. Neither writes modules.

Wall and CPU times cover the entire process. Observed runs also elaborate the
observer and interpret the checks, and suppress compilation outside notation.
Use phase times and page faults to interpret differences between the two runs.
"""
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

# Balance three slow modules by their cold-build times (46 min vs 25 + 21 min).
FIXED = (
    "LogBound/CatalogueLevels/PaidCharts",
    "LogBound/MarkedCentres/OrderedSeedTrace",
    "Standard/PermutationModule",
    "LogBound/TorusSelection/OriginPrices",
)
NOTATION = re.compile(r"^\s*(?:(?:local|scoped)\s+)?(?:notation|infix[lr]?|prefix|postfix)\b", re.M)
FIXED_PATHS = tuple(Path("SectionConjecture", name + ".lean") for name in FIXED)


def select(paths, seed, per_group=23):
    """Alternate slots on the same deterministic list. Include ordinary project imports."""
    chosen = list(FIXED_PATHS)
    paths = set(paths)
    if not paths.issuperset(chosen):
        raise ValueError("Missing fixed comparison file")
    groups = [[], []]
    for path in paths.difference(chosen):
        groups[bool(NOTATION.search(path.read_text()))].append(path)
    for group in groups:
        if len(group) < per_group:
            raise ValueError("Too few files for a complete sample")
        chosen += sorted(group, key=lambda p: hashlib.sha256(f"{seed}/{p}".encode()).digest())[:per_group]
    return chosen


ERRORS = {11: "parse error", 12: "elaboration error", 13: "import error"}
KILLED = (137, -9)
REVIEW = re.compile(rb"ObserveCompilation review [^\r\n]+ at line [0-9]+")
PHASE = re.compile(rb"ObserveCompilation (imports|inspection|commands) [0-9]+ ms")
AFTER_TACTIC = re.compile(rb"ObserveCompilation after an unlisted tactic at line [0-9]+")


def outcome(code, log, observed):
    # timeout -k may kill its own process group. A 137 can also mean an OOM kill.
    if code in KILLED:
        return "timeout or kill"
    if code == 124:
        return "timeout"
    if observed:
        if code == 10:
            for line in log:
                if REVIEW.fullmatch(line.strip()):
                    return line.decode().strip().removeprefix("ObserveCompilation ")
            return "inconclusive"
        if code == 0:
            markers = []
            for raw in log:
                line = raw.strip()
                if REVIEW.fullmatch(line) or AFTER_TACTIC.fullmatch(line):
                    return "inconclusive"
                if match := PHASE.fullmatch(line):
                    markers.append(match[1])
                elif line == b"ObserveCompilation complete":
                    markers.append(b"complete")
            if markers == [b"imports", b"inspection", b"commands", b"complete"]:
                return "passed"
        return ERRORS.get(code, "inconclusive")
    return {0: "passed", 1: "error"}.get(code, "interrupted")


def diagnostics(log):
    log.seek(max(0, log.seek(0, 2) - 4096))
    for line in log.read().decode(errors="replace").splitlines()[-16:]:
        print("  |", line.replace("##[", "# ["), flush=True)


def resources(stats, code):
    # After a forced kill GNU time may report only timeout's own resource use.
    if code in KILLED:
        return None
    try:
        fields = stats.read_bytes().split()
    except FileNotFoundError:
        return None
    decimal = rb"[0-9]+(?:\.[0-9]+)?"
    if len(fields) != 5 or not all(re.fullmatch(pattern, field) for pattern, field in
                                   zip((decimal, rb"[0-9]+", decimal, decimal, rb"[0-9]+"), fields)):
        return None
    return [field.decode() for field in fields]


def measure(path, observed, deadline, record=None):
    remaining = int(deadline - time.monotonic())
    if remaining <= 0:
        return "out of time"
    limit = min(remaining, 6000 if path in FIXED_PATHS else 1800)
    lean = ["lean", "-j2", "-DElab.async=false"]
    if observed:
        lean.extend(["--run", "scripts/ObserveCompilation.lean", "--survey"])
    else:
        lean.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"])
    # GNU time measures this invocation's peak RSS in KiB, including child processes.
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as log:
        stats = Path(tmp, "stats")
        result = subprocess.run(["time", "-q", "-f", "%e %M %U %S %F", "-o", stats, "timeout", "-k", "10",
                                 str(limit), *lean, path], stdout=log, stderr=subprocess.STDOUT)
        log.seek(0)
        status = outcome(result.returncode, log, observed)
        label = "observed" if observed else "ordinary"
        figures = resources(stats, result.returncode)
        if figures is None:
            if status == "passed" or status.startswith("review "):
                status = "inconclusive"
            print(label, path, status, "resource figures unavailable", flush=True)
        else:
            seconds, rss, user, system, faults = figures
            print(label, path, status, f"{seconds}s {int(rss)} KiB", flush=True)
            print(f"  CPU {user}s user {system}s system, {faults} major page faults", flush=True)
            if record is not None:
                record.update(wall=float(seconds), rss=int(rss), user=float(user), system=float(system),
                              faults=int(faults))
        if observed:
            log.seek(0)
            context = ""
            for line in log:
                if AFTER_TACTIC.fullmatch(line.strip()):
                    context = " (" + line.decode().strip().removeprefix("ObserveCompilation ") + ")"
                    print("  Later observations" + context, flush=True)
                elif REVIEW.fullmatch(line.strip()):
                    review = line.decode().strip()
                    print(" ", review + context, flush=True)
                    if record is not None:
                        reason = review.removeprefix("ObserveCompilation review ").rsplit(" at line ", 1)[0]
                        record.setdefault("reviews", set()).add(reason)
                elif PHASE.fullmatch(line.strip()):
                    print(" ", line.decode().strip(), flush=True)
                    if record is not None and figures is not None:
                        _, phase, millis, _ = line.decode().split()
                        record[phase] = int(millis)
        if status != "passed" and not status.startswith("review "):
            diagnostics(log)
        return status


def compare(paths, deadline, slot):
    counts = Counter()
    for i, path in enumerate(paths):
        # Balance which process gets the warm filesystem cache, including across slots.
        first = bool((i + slot) % 2)
        pair = {observed: measure(path, observed, deadline) for observed in (first, not first)}
        ordinary, observed = pair[False], pair[True]
        if ordinary != "passed":
            counts["ordinary " + ordinary] += 1
            continue
        counts["review" if observed.startswith("review ") else observed] += 1
    return counts


def main(slot):
    import project_modules

    if slot not in (0, 1):
        raise ValueError("Expected slot 0 or 1")
    seed = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    try:
        stamp = Path(".lake/project-cache").read_text().splitlines()
    except FileNotFoundError:
        stamp = []
    if stamp != [seed]:
        raise SystemExit("This sample needs the complete ordinary build of this exact commit")
    paths = [Path(*name.split(".")).with_suffix(".lean") for name in project_modules.all_modules()]
    batch = select(paths, seed)[slot::2]
    print("Sample", seed, "slot", slot, *batch, sep="\n", flush=True)
    counts = compare(batch, time.monotonic() + 285 * 60, slot)
    print("Summary", dict(counts))
    rate = f"**Review requested for {counts['review']} of {len(batch)} files ({counts['review']/len(batch):.1%}).**"
    print(rate)
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as stream:
            print(f"## Observer slot {slot}\n\n{rate}\n\nReview means an unfamiliar construct. "
                  "It implies no fault in the contribution.", file=stream)
    for error in ERRORS.values():
        if counts[error]:
            raise SystemExit(f"Observed {error.split()[0]} failed where ordinary Lean passed. "
                             "See per-file measurements above.")
    if counts["passed"] + counts["review"] != len(batch):
        raise SystemExit("Incomplete sample. See per-file measurements above.")


if __name__ == "__main__":
    main(int(sys.argv[1]))
