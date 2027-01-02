"""The steps around the build jobs of the clean build. See clean-build.md.

    start           choose the earlier clean build to start from
    pack            check what the build jobs saved and write one archive in numbered parts
    compare         compare it with the ordinary build of the same commit
    parts, list     publish the parts, and last the signed list of their digests
    times LOG...    print the slow modules in the job logs of a cold run

Nothing here runs Lean or a compiled file.
"""
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import time

_spec = importlib.util.spec_from_file_location("clean_build", Path(__file__).with_name("clean-build.py"))
build = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(build)
cache = build.cache
LANE, ORDINARY = "clean-builds", "project-builds"
RESULT = Path("clean-result")
KEEP = 20  # published clean builds


def output(**values):
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        for name, value in values.items():
            print(f"{name}={value}", file=f)


def stored(release):
    """The assets of a release, none if it doesn't exist yet. Selects it for `cache`."""
    cache.RELEASE = release
    for page in itertools.count(1):
        releases = cache.api(f"repos/{cache.REPO}/releases?per_page=100&page={page}")
        if any(r["tag_name"] == release for r in releases):
            return cache.release_assets()
        if len(releases) < 100:
            return {}


def newest():
    """The newest clean build of an ancestor, as commit and digest of its list. GitHub must confirm
    that this workflow signed the list on main, for that commit."""
    files = stored(LANE)
    for commit in cache.git("rev-list", "--first-parent", "HEAD").split():
        name = f"{commit}{cache.SUFFIX}.parts"
        if name in files:
            with tempfile.TemporaryDirectory() as temp:
                path = os.path.join(temp, name)
                cache.fetch(name, path)
                subprocess.run(["gh", "attestation", "verify", path, "--repo", cache.REPO, "--signer-workflow",
                                f"{cache.REPO}/.github/workflows/clean-build.yml", "--source-ref",
                                "refs/heads/main", "--source-digest", commit, "--deny-self-hosted-runners"], check=True)
                return f"{commit} {cache.digest(path)}"
    return ""


def start(cold, publish=False):
    commit = os.environ["GITHUB_SHA"]
    if f"{commit}{cache.SUFFIX}.parts" not in stored(ORDINARY):
        message = ("No ordinary archive for this commit yet. Wait for project-builds before publishing. "
                   "If it never appears, rerun queue-run for that commit or use the next merge.")
        build.report(message)
        if publish:
            sys.exit(message)
    base = "" if cold else newest()
    reused, batches = build.work(base)
    mode = "waves" if batches["wave1-0"] else "finish" if batches["finish-0"] else "none"
    times = build.measured()
    if sum(times.get(m, build.GUESS) for m in batches["finish-0"]) > 2 * build.COMPILERS * build.BUDGET:
        sys.exit("The waves don't cover the project any more. Add one to the workflow and to WAVES.")
    build.report(f"Start from {base.split()[0] if base else 'nothing'}. Reuse {len(reused)} modules, "
                 f"compile {sum(map(len, batches.values()))} ({mode}).")
    output(base=base, mode=mode)


def pack(reused, batches, commit):
    """One archive of the whole project. The files of reused modules come from the earlier clean
    build, so a build job can only change modules that it was asked to compile."""
    RESULT.mkdir()
    Path(".lake").mkdir(exist_ok=True)
    stem = RESULT / (commit + cache.SUFFIX)
    sizes, now = {}, int(time.time())
    with subprocess.Popen(["bash", "-o", "pipefail", "-c", 'zstd -q -T0 -3 | split -b 1900m -d -a 2 - "$1"',
                           "_", f"{stem}.part"], stdin=subprocess.PIPE) as pipe:
        with tarfile.open(fileobj=pipe.stdin, mode="w|") as tar:
            for name, size, src in itertools.chain(build.reusable(reused), build.saved(batches)):
                if name in sizes:
                    raise ValueError("Expected distinct files")
                info = tarfile.TarInfo(name)
                info.size, info.mtime = size, now
                sizes[name] = size
                tar.addfile(info, src)
    if pipe.returncode:
        raise ValueError("Packing failed")
    build.validate(sizes, [*reused, *itertools.chain(*batches.values())])
    parts = sorted(RESULT.iterdir())
    listing = Path(f"{stem}.parts")
    listing.write_text(json.dumps([[p.stat().st_size, cache.digest(p)] for p in parts]))
    build.report(f"Complete project: {len(sizes)} files, {sum(sizes.values()):,} bytes, in {len(parts)} parts "
                 f"of together {sum(p.stat().st_size for p in parts):,} bytes.")
    output(digest=cache.digest(listing))


def checked(commit, digest):
    """The list and the parts that `pack` wrote, and nothing else."""
    listing = RESULT / f"{commit}{cache.SUFFIX}.parts"
    if cache.digest(listing) != digest:
        raise ValueError("Wrong list of parts")
    expected = json.loads(listing.read_text())
    parts = [RESULT / f"{commit}{cache.SUFFIX}.part{i:02}" for i in range(len(expected))]
    if {*RESULT.iterdir()} != {listing, *parts} or [[p.stat().st_size, cache.digest(p)] for p in parts] != expected:
        raise ValueError("Wrong parts")
    return listing, parts


def digests(*parts):
    """The SHA-256 of each file. Lake's traces also record the compiler's command line, with the
    place of the compiler and the search path. Leave that out, and nothing else."""
    found = {}
    for name, _, src in build.unpacked(*parts):
        name = name.removeprefix("./")
        if name in found:
            raise ValueError("Expected distinct files")
        if name.endswith(".trace"):
            trace = json.loads(src.read())
            log = trace["log"]
            if log and log[0]["level"] == "trace" and log[0]["message"].startswith(".> LEAN_PATH="):
                del log[0]
            found[name] = hashlib.sha256(json.dumps(trace, sort_keys=True).encode()).hexdigest()
        else:
            found[name] = hashlib.file_digest(src, "sha256").hexdigest()
    return found


def leftover(name, modules):
    """Why only an ordinary build has this file, or None. Those keep the files of earlier builds."""
    if name == "modules.json":
        return "the merge queue's index"
    if re.fullmatch(r"(lib/lean|ir)/SectionConjecture/.+\.tmp\.\d+", name):
        return "files of an interrupted compiler"
    if re.match(r"(lib/lean|ir)/SectionConjecture/", name) and cache.module_of(name) not in modules:
        return "files of modules that the project no longer has"


def compare(commit, parts, modules):
    """Fail if a build of the same commit differs in a way that isn't explained above."""
    ours, unexplained = digests(*parts), []
    for release in (ORDINARY, LANE):
        sizes = {name: a["size"] for name, a in stored(release).items()}
        if f"{commit}{cache.SUFFIX}.parts" not in sizes:
            if release == ORDINARY:
                sys.exit("No ordinary build for comparison. Re-run failed jobs after publication.")
            build.report(f"`{release}` has no build of this commit to compare with.")
            continue
        with tempfile.TemporaryDirectory() as temp:
            archive = os.path.join(temp, "other")
            cache.download(commit, sizes, archive)
            theirs = digests(archive)
        counts, before = {}, len(unexplained)
        for name in sorted(ours.keys() | theirs.keys()):
            if name in ours and ours[name] == theirs.get(name):
                why = "equal traces, apart from the command line" if name.endswith(".trace") else "equal files"
            else:
                why = leftover(name, modules) if release == ORDINARY and name not in ours else None
            if why:
                counts[why] = counts.get(why, 0) + 1
            else:
                unexplained.append(f"{release}: {name}")
        build.report(f"Compared with `{release}`: " + ", ".join(f"{counts[why]} {why}" for why in sorted(counts))
                     + f", {len(unexplained) - before} unexplained differences.")
    if unexplained:
        build.report("**Unexplained differences**\n\n" + "\n".join(f"- `{d}`" for d in unexplained[:50]))
        sys.exit(f"{len(unexplained)} files differ. Find out why before this build is published or reused.")


def publish(commit, listing, parts):
    """Without `parts`, publish the list. Only the list makes a build visible. Never replace one."""
    files = stored(LANE)
    if cache.RELEASE != "clean-builds" or listing.name != commit + cache.SUFFIX + ".parts":
        raise ValueError("Unexpected publication target")
    if listing.name in files:
        build.report("This commit already has a clean build. It stays as it is.")
        return
    upload = ["gh", "release", "upload", LANE, "--repo", cache.REPO]
    if parts:
        if subprocess.run(["gh", "release", "view", LANE, "--repo", cache.REPO], capture_output=True).returncode:
            subprocess.run(["gh", "release", "create", LANE, "--repo", cache.REPO, "--prerelease", "--title",
                            "Clean builds", "--notes", "The compiled project, built only from sources and earlier "
                            "clean builds. On trial, nothing uses these files yet. See scripts/clean-build.md."],
                           check=True)
        # A retry may replace unfinished parts, never a completed manifest.
        subprocess.run([*upload, "--clobber", *map(str, parts)], check=True)
        output(new="true")
    else:
        for i, (size, digest) in enumerate(json.loads(listing.read_text())):
            name = f"{commit}{cache.SUFFIX}.part{i:02}"
            asset = files.get(name, {})
            if asset.get("size") != size or asset.get("digest") != "sha256:" + digest:
                raise ValueError(f"Missing or incomplete upload of {name}")
        subprocess.run([*upload, str(listing)], check=True)
        cache.prune(KEEP)
        build.report(f"Published the clean build of {commit}.")


def times(logs):
    """Lines for clean-build-times.txt."""
    found = {}
    for log in logs:
        for name, seconds in re.findall(r" Built (SectionConjecture[\w.]*) \((\d+)s\)\s", Path(log).read_text()):
            if int(seconds) >= 60:
                found[name] = int(seconds)
    return [f"{seconds} {name}" for name, seconds in sorted(found.items(), key=lambda x: (-x[1], x[0]))]


def main(action, *args):
    if action == "times":
        print("# Seconds of the modules that took a minute or more in a whole clean build, for clean-build.py.\n"
              "# To renew: download the logs of a cold run's jobs, then scripts/clean-lane.py times LOG... > this file.")
        print("\n".join(times(args)))
        return
    commit = os.environ["GITHUB_SHA"]
    if action == "start":
        start(os.environ["COLD"] == "true", os.environ["PUBLISH"] == "true")
    elif action == "pack":
        reused, batches = build.work(os.environ["BASE"])
        pack(reused, {k: names for k, names in batches.items() if names}, commit)
    else:
        listing, parts = checked(commit, os.environ["DIGEST"])
        if action == "compare":
            compare(commit, parts, set(cache.extra.project()))
        elif action in ("parts", "list"):
            publish(commit, listing, parts if action == "parts" else [])
        else:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(*sys.argv[1:])
