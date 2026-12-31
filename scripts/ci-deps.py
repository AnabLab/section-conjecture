#!/usr/bin/env python3
"""The dependencies as CI needs them: compiled, patched, and without what this project never reads.

    scripts/ci-deps.py get          # download and unpack them, and the Lean toolchain
    scripts/ci-deps.py sources      # fetch the source files that this checkout needs and they lack
    scripts/ci-deps.py pack DIR     # for CI on main, after a build: write them to the new DIR
    scripts/ci-deps.py upload DIR   # upload what `pack` made

The runner's disk limits how fast CI can set up the dependencies (about 30 GB in 800,000 files).
Most of the files are sources of modules that nothing here imports. So `pack` leaves out these
sources, their compiled files, and the contents of the packages' git history. It DELETES them in
.lake/packages, so this is for CI only. The rest goes into archives that `get` unpacks at the same
time while it downloads them. They are assets of the release `ci-deps`: <key>.json lists the
newest archives for a key of scripts/cache-key.sh.

A pull request may import a module that was left out. `sources` fetches its source and those of
what it imports; then scripts/cache-get.sh does the rest, as it does for everybody.
`get` exits 1 if it fails; then CI sets up the dependencies as on any other computer.
"""
import concurrent.futures
import datetime as dt
import hashlib
import heapq
import importlib.util
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ.get("CACHE_REPO", "AnabLab/section-conjecture")
TAG = "ci-deps"
PARTS = 16
KEEP = {"lakefile.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json", "LICENSE", "NOTICE"}


def load(name):
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


extra = load("extra-cache")
LEFT_OUT = os.path.join(extra.PACKAGES, "left-out.txt")  # package, tab, file


def run(*args, **options):
    return subprocess.run(args, check=True, stdout=subprocess.PIPE, **options).stdout


def git(folder, *args, **options):
    return run("git", "-C", folder, *args, **options)


def key():
    return run(os.path.join(HERE, "cache-key.sh"), text=True).strip()


# --- pack

def slim(package, needed, outputs):
    """Delete in a package what the project doesn't read, and return the source files among it.
    `needed`: source files to keep; `outputs`: build outputs to keep. Git doesn't notice: it is told
    not to expect these files, and to ask the remote for contents that it lacks."""
    changed = set(git(package, "diff", "--name-only", "-z", "HEAD").decode().split("\0"))
    for folder, _, names in os.walk(os.path.join(package, ".")):
        if "/.lake/build/" in folder + "/":
            for name in names:
                path = os.path.normpath(os.path.join(folder, name))
                if extra.module_of(path) and path not in outputs:
                    os.remove(path)
    gone = []
    for f in git(package, "ls-files", "-z").decode().split("\0"):
        path = os.path.join(package, f)
        if not f or f in changed:
            continue
        if os.path.lexists(path):
            if os.path.basename(f) in KEEP or "patches/" in f or os.path.realpath(path) in needed:
                continue
            os.remove(path)
        gone.append(f)
    if gone:
        git(package, "update-index", "-z", "--skip-worktree", "--stdin", input="\0".join(gone).encode() + b"\0")
    return [f for f in gone if f.endswith(".lean")]


def forget_contents(package):
    """Keep only the commit and its directory listings in a package's git repository, and the
    contents of the files that are changed here."""
    if subprocess.run(["git", "-C", package, "config", "extensions.partialClone"],
                      stdout=subprocess.DEVNULL).returncode == 0:
        return
    before = git(package, "status", "--porcelain")
    commit = git(package, "rev-parse", "HEAD", text=True).strip()
    small, own = os.path.abspath(os.path.join(package, ".git-small")), os.path.join(package, ".git")
    run("git", "init", "-q", "--bare", small)
    git(small, "fetch", "-q", "--depth", "1", "--filter=blob:none",
        git(package, "remote", "get-url", "origin", text=True).strip(), commit)
    run("rm", "-rf", os.path.join(own, "objects"))
    os.rename(os.path.join(small, "objects"), os.path.join(own, "objects"))
    os.replace(os.path.join(small, "shallow"), os.path.join(own, "shallow"))
    run("rm", "-rf", small)
    for name, value in (("core.repositoryformatversion", "1"), ("extensions.partialClone", "origin"),
                        ("remote.origin.promisor", "true"), ("remote.origin.partialclonefilter", "blob:none")):
        git(package, "config", name, value)
    git(package, "diff", "HEAD")  # Lake asks for this, so fetch these contents now
    if git(package, "status", "--porcelain") != before:
        raise RuntimeError(f"{package} looks different to git now")


def shares(top, count=PARTS):
    """Split the files below `top` into lists of about the same size. The files of a folder stay
    together. Links and empty folders count as files."""
    groups = {}
    for folder, dirs, names in os.walk(top):
        links = [d for d in dirs if os.path.islink(os.path.join(folder, d))]
        for path in [os.path.join(folder, n) for n in names + links] or ([] if dirs else [folder]):
            group = groups.setdefault(folder, [0, []])
            group[0] += os.lstat(path).st_size + 4096
            group[1].append(path)
    heap, lists = [(0, i) for i in range(count)], [[] for _ in range(count)]
    for size, paths in sorted(groups.values(), key=lambda g: (-g[0], g[1])):
        total, i = heapq.heappop(heap)
        lists[i] += paths
        heapq.heappush(heap, (total + size, i))
    return [l for l in lists if l]


def pack(out):
    os.chdir(extra.ROOT)
    os.makedirs(out)
    wanted = extra.closure()
    lacking = sorted(m for m, built in wanted.items() if not built)
    if lacking:
        sys.exit(f"not compiled: {' '.join(lacking[:5])}; run lake build first")
    outputs = set(extra.files())
    needed = {os.path.realpath(os.path.join(src, m.replace(".", "/") + ".lean"))
              for m in wanted for _, src in extra.source_dirs()}
    run("find", extra.PACKAGES, "-path", "*/.lake/build/*", "-name", "*" + extra.SETUP, "-delete")

    def one(name):
        package = os.path.join(".lake/packages", name)
        gone = []
        if name != "mathlib" and name not in extra.MATHLIB_DEPS:
            gone = slim(package, needed, outputs)
        forget_contents(package)
        return [f"{name}\t{f}\n" for f in gone]
    names = sorted(n for n in os.listdir(".lake/packages") if os.path.isdir(os.path.join(".lake/packages", n)))
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        with open(LEFT_OUT, "w") as f:
            for lines in pool.map(one, names):
                f.writelines(lines)
    run("lake", "env", "true")  # Lake still accepts them

    home = os.path.expanduser("~")
    k = key()
    stem = f"{k}-{os.environ.get('GITHUB_RUN_ID', 'local')}"
    jobs = [(f"{stem}-{i:02}.tar.zst", ".", paths) for i, paths in enumerate(shares(".lake/packages"))]
    jobs.append((f"{stem}-toolchain.tar.zst", "~", [".elan"]))

    def archive(job):
        name, base, paths = job
        listing = os.path.join(out, name + ".list")
        with open(listing, "w") as f:
            f.write("\0".join(paths) + "\0")
        options = "--recursion --exclude=.elan/tmp --exclude=.elan/downloads" if base == "~" else "--no-recursion"
        run("bash", "-o", "pipefail", "-c",
            f'tar --format=posix {options} -C "$1" --null -T "$2" -cf - | zstd -q -5 --long=27 -o "$3"',
            "_", home if base == "~" else ".", os.path.abspath(listing), os.path.join(out, name))
        os.remove(listing)
        return {"name": name, "base": base, "size": os.path.getsize(os.path.join(out, name))}
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        parts = list(pool.map(archive, jobs))
    with open(os.path.join(out, f"{k}.json"), "w") as f:
        json.dump({"parts": parts}, f, indent=1)
    print(f"{len(parts)} archives, {sum(p['size'] for p in parts) / 1e9:.1f} GB")


# --- upload

def assets():
    release = json.loads(run("gh", "api", f"repos/{REPO}/releases/tags/{TAG}"))["id"]
    out = run("gh", "api", "--paginate", f"repos/{REPO}/releases/{release}/assets?per_page=100", "--jq", ".[]", text=True)
    return [json.loads(l) for l in out.split("\n") if l.strip()]


def outdated(found, indexes, now, hours=3, days=14):
    """Of the release's assets, those that nobody needs: indexes for keys that weren't renewed for
    a while, and archives that no other index lists. A job that has just read an index still needs
    what it lists, so nothing young goes."""
    def age(a):
        return now - dt.datetime.fromisoformat(a["created_at"].replace("Z", "+00:00"))
    newest = max((a["created_at"] for a in found if a["name"] in indexes), default="")
    old = {a["name"] for a in found
           if a["name"] in indexes and age(a) > dt.timedelta(days=days) and a["created_at"] != newest}
    used = {p["name"] for name, index in indexes.items() if name not in old for p in index["parts"]}
    return [a for a in found if a["name"] in old
            or a["name"] not in indexes and a["name"] not in used and age(a) > dt.timedelta(hours=hours)]


def upload(folder):
    names = sorted(os.listdir(folder))
    index = next(n for n in names if n.endswith(".json"))
    with open(os.path.join(folder, index)) as f:
        parts = json.load(f)["parts"]
    if subprocess.run(["gh", "release", "view", TAG, "--repo", REPO], capture_output=True).returncode != 0:
        run("gh", "release", "create", TAG, "--repo", REPO, "--prerelease", "--title", "Dependencies for CI",
            "--notes", "The compiled dependencies as this repository's CI needs them (scripts/ci-deps.py). "
                       "On your own computer, use scripts/cache-get.sh.")
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        list(pool.map(lambda p: run("gh", "release", "upload", TAG, "--repo", REPO, "--clobber",
                                    os.path.join(folder, p["name"])), parts))
    sizes = {a["name"]: a["size"] for a in assets()}
    for p in parts:
        if sizes.get(p["name"]) != p["size"]:
            sys.exit(f"the upload of {p['name']} is incomplete")
    # Only now the index, so that nobody finds archives that aren't there.
    run("gh", "release", "upload", TAG, "--repo", REPO, "--clobber", os.path.join(folder, index))
    found = assets()
    indexes = {a["name"]: json.loads(run("gh", "api", "-H", "Accept: application/octet-stream",
                                         f"repos/{REPO}/releases/assets/{a['id']}"))
               for a in found if a["name"].endswith(".json")}
    for a in outdated(found, indexes, dt.datetime.now(dt.timezone.utc)):
        print("deleting", a["name"])
        run("gh", "api", "-X", "DELETE", f"repos/{REPO}/releases/assets/{a['id']}")


# --- get

CURL = ["curl", "-sSfL", "--retry", "4", "--retry-all-errors", "--connect-timeout", "20"]


def get():
    os.chdir(extra.ROOT)
    base = f"https://github.com/{REPO}/releases/download/{TAG}"
    k = key()
    index = subprocess.run([*CURL, f"{base}/{k}.json"], capture_output=True)
    if index.returncode != 0:
        sys.exit("there are no packed dependencies for this version")
    # Let Linux keep more of what is written in memory for a while: the disk is slow.
    subprocess.run(["sudo", "-n", "sysctl", "-q", "-w", "vm.dirty_ratio=70", "vm.dirty_background_ratio=2"],
                   stderr=subprocess.DEVNULL)

    def fetch(part):
        for attempt in range(3):
            done = subprocess.run(
                ["bash", "-o", "pipefail", "-c", '"${@:3}" "$1" | zstd -q -dc --long=27 | tar -C "$2" -xf -', "_",
                 f"{base}/{part['name']}", os.path.expanduser(part["base"]), *CURL, "--speed-time", "30",
                 "--speed-limit", "10000"])
            if done.returncode == 0:
                return True
        return False
    with concurrent.futures.ThreadPoolExecutor(PARTS + 1) as pool:
        if not all(pool.map(fetch, json.loads(index.stdout)["parts"])):
            sys.exit("downloading the packed dependencies failed")
    print(f"Restored {TAG}/{k}.json (index SHA-256 {hashlib.sha256(index.stdout).hexdigest()})")


# --- sources

def restore(package, files):
    """Fetch these files of a package that `slim` deleted."""
    names, chosen = "\0".join(files).encode() + b"\0", set(files)
    staged = [e.split("\t", 1) for e in git(package, "ls-files", "-s", "-z").decode().split("\0") if e]
    blobs = sorted({meta.split()[1] for meta, f in staged if f in chosen})
    # All at once; otherwise git asks the remote for one file after the other.
    git(package, "-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "origin", "--no-tags",
        "--no-write-fetch-head", "--recurse-submodules=no", "--filter=blob:none", "--stdin",
        input="\n".join(blobs).encode() + b"\n")
    git(package, "update-index", "-z", "--no-skip-worktree", "--stdin", input=names)
    git(package, "checkout-index", "-z", "--stdin", input=names)


def sources():
    """Repeat until every module that is imported, directly or not, is there."""
    # A cache hit can predate a patch, even when no olean is missing.
    # Apply it before following imports, which the patch may itself change.
    packed = os.path.exists(LEFT_OUT)
    patched = set()
    for name in ("TauCeti", "Stacks"):
        package = os.path.join(extra.PACKAGES, name)
        if not os.path.isdir(package):
            continue
        path = os.path.join(HERE, name + "-compat.patch")
        with open(path) as patch:
            files = [line[6:].rstrip() for line in patch if line.startswith("+++ b/")]
        missing = [f for f in files if not os.path.exists(os.path.join(package, f))]
        if packed and missing:
            restore(package, missing)
        run(os.path.join(HERE, "patch-compat.sh"), name)
        # patch-compat.sh preserves local edits on conflict. CI must detect that case.
        git(package, "apply", "--reverse", "--check", path)
        patched.update(os.path.join(package, f) for f in files if f.endswith(".lean"))
    if not packed:
        return 0
    left = {}  # module -> (package, file); a package may have several source folders
    folders, dirs = {}, extra.source_dirs()
    for base, src in dirs:
        name = os.path.relpath(base, extra.PACKAGES).split(os.sep)[0]
        folders.setdefault(name, []).append(os.path.relpath(src, os.path.join(extra.PACKAGES, name)))
    with open(LEFT_OUT) as f:
        for line in f:
            name, file = line.rstrip("\n").split("\t")
            for src in folders.get(name, ()):
                rel = file if src == "." else file[len(src) + 1:] if file.startswith(src + "/") else None
                if rel:
                    left.setdefault(rel[:-5].replace("/", "."), (name, file))

    def compiled(base, path):
        return os.path.exists(os.path.join(base, ".lake/build/lib/lean", path + ".olean"))

    def not_compiled(module):
        """The module's source file, if it is here without an .olean."""
        path = module.replace(".", "/")
        for base, src in dirs:
            file = os.path.join(src, path + ".lean")
            if os.path.exists(file):
                return None if compiled(base, path) else file

    todo, seen, count = {i for found in extra.project().values() for i in found}, set(), 0
    # A compiled parent can hide a patched module whose old .olean predates a new import.
    # Start at those patched sources too. Uncompiled ones are read below only if needed.
    for base, src in dirs:
        for file in patched:
            if file.startswith(src + os.sep) and compiled(base, file[len(src) + 1:-5]):
                with open(file, errors="replace") as text:
                    todo.update(extra.imports(text.read()))
    while todo := todo - seen:
        seen |= todo
        packages, read = {}, []
        for m in todo:
            if m in left and not os.path.exists(os.path.join(extra.PACKAGES, *left[m])):
                packages.setdefault(left[m][0], []).append(left[m][1])
            elif file := not_compiled(m):
                read.append(file)
        todo = set()
        for name, files in packages.items():
            package = os.path.join(extra.PACKAGES, name)
            if files:
                restore(package, files)
                count += len(files)
            read += [os.path.join(package, f) for f in files]
        for file in read:
            with open(file, errors="replace") as text:
                todo |= set(extra.imports(text.read()))
    if count:
        print(f"fetched {count} source files that were left out")
    return count


if __name__ == "__main__":
    command, *args = sys.argv[1:] or ["help"]
    if command not in ("get", "sources", "pack", "upload"):
        sys.exit(__doc__)
    {"get": get, "sources": sources, "pack": pack, "upload": upload}[command](*args)
