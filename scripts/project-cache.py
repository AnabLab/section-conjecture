#!/usr/bin/env python3
"""Fetch the project's own modules, compiled, from the merge queue's builds.

    python3 scripts/project-cache.py
    python3 scripts/project-cache.py --check-age  # report a stale release to the queue monitor

CI stores the build of each commit that lands on main in the release
`project-builds` (job `queue-run` in .github/workflows/ci.yml). This takes the
newest one that your checkout contains. It installs the modules whose files, and
all project files they import, are the same here as in that commit. Everything else
stays as it is, so `lake build` compiles only what you changed. scripts/cache-get.sh
runs this. Don't run it during a `lake build`.

The publishing job runs this with --publish COMMIT ARCHIVE. Each release asset
must be smaller than 2 GiB. Upload the numbered parts first, then the manifest
(a list of sizes and SHA-256 digests in part order) as the completion marker.
To replace a complete but bad build, delete its .parts file before publishing again.
"""
import datetime as dt
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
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


def api(path):
    try:
        return json.loads(subprocess.check_output(["gh", "api", path], stderr=subprocess.DEVNULL))
    except (OSError, subprocess.CalledProcessError):
        with urllib.request.urlopen(f"https://api.github.com/{path}", timeout=30) as r:
            return json.load(r)


def release_assets():
    # The release response embeds only the first 30 assets.
    path = f"repos/{REPO}/releases"
    release = api(f"{path}/tags/{RELEASE}")["id"]
    files = {}
    page = 1
    while True:
        batch = api(f"{path}/{release}/assets?per_page=100&page={page}")
        files.update((a["name"], a) for a in batch if a["state"] == "uploaded")
        if len(batch) < 100:
            return files
        page += 1


def assets():
    return {name: a["size"] for name, a in release_assets().items()}


def builds(files):
    # Only a single archive or a final manifest marks a published commit.
    markers = (name for name in files if re.fullmatch(r"[0-9a-f]{40}\.tar\.zst(?:\.parts)?", name))
    return sorted(markers, key=lambda name: files[name]["created_at"], reverse=True)


def prune(keep=100):
    """Keep the latest multipart builds. Never touch the old single archives."""
    files = release_assets()
    manifests = [name for name in builds(files) if name.endswith(".parts")]
    for marker in manifests[keep:]:
        # Hide this build before removing any of its parts. Use IDs so a
        # replacement cannot be deleted, even if another job prunes too.
        part = re.escape(marker.removesuffix(".parts")) + r"\.part[0-9]{2}"
        for name in [marker] + [n for n in files if re.fullmatch(part, n)]:
            asset = files[name]["id"]
            try:
                subprocess.run(["gh", "api", "--include", "--method", "DELETE",
                                f"repos/{REPO}/releases/assets/{asset}"],
                               check=True, capture_output=True, text=True)
            except subprocess.CalledProcessError as e:
                # Another publisher may have removed this asset first.
                if not re.match(r"HTTP/\S+ 404(?:\s|$)", e.stdout or ""):
                    if e.stderr:
                        sys.stderr.write(e.stderr)
                    raise


def check_age(now):
    files = release_assets()
    names = builds(files)
    if not names:
        sys.exit("No published project builds found")
    latest = names[0]
    stamp = files[latest]["created_at"]
    if now - dt.datetime.fromisoformat(stamp.replace("Z", "+00:00")) > dt.timedelta(hours=3):
        sys.exit(f"Latest project build {latest[:12]} is over three hours old ({stamp})")


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read_manifest(path):
    with open(path) as f:
        parts = json.load(f)
    if not isinstance(parts, list) or not 1 <= len(parts) <= 100:
        raise ValueError("invalid part count")
    for row in parts:
        if (not isinstance(row, list) or len(row) != 2 or type(row[0]) is not int or row[0] <= 0
                or not isinstance(row[1], str) or not re.fullmatch("[0-9a-f]{64}", row[1])):
            raise ValueError("invalid part description")
    return parts


def matches(asset, size, sha):
    return asset.get("size") == size and asset.get("digest") == "sha256:" + sha


def publish(commit, archive, part_size="1900m"):
    files = release_assets()
    name = commit + SUFFIX
    marker = name + ".parts"
    with tempfile.TemporaryDirectory() as tmp:
        base = os.path.join(tmp, name)
        manifest = base + ".parts"
        if marker in files:
            # A second build need not be byte-identical. Keep a complete first
            # build even then. A network failure stops us before any replacement.
            fetch(marker, manifest)
            try:
                stored = read_manifest(manifest)
            except ValueError:
                stored = None
            if stored and all(matches(files.get(f"{name}.part{i:02}", {}), *row)
                              for i, row in enumerate(stored)):
                print(f"Already published the build of {commit}")
                return
        subprocess.run(["split", "-b", part_size, "-d", "-a", "2", archive, base + ".part"], check=True)
        parts = [os.path.join(tmp, n) for n in sorted(os.listdir(tmp)) if n != marker]
        rows = [[os.path.getsize(p), digest(p)] for p in parts]
        missing = [p for p, row in zip(parts, rows)
                   if not matches(files.get(os.path.basename(p), {}), *row)]
        upload = ["gh", "release", "upload", RELEASE, "--repo", REPO, "--clobber"]
        if missing:
            subprocess.run(upload + missing, check=True)
        with open(manifest, "w") as f:
            json.dump(rows, f)
        if not matches(files.get(marker, {}), os.path.getsize(manifest), digest(manifest)):
            subprocess.run(upload + [manifest], check=True)


def fetch(name, path):
    url = f"https://github.com/{REPO}/releases/download/{RELEASE}/{name}"
    subprocess.run(["curl", "-fsSL", "--retry", "3", "-o", path, url], check=True)


def download(commit, sizes, archive):
    base = commit + SUFFIX
    if base in sizes:
        fetch(base, archive)
        return
    manifest = base + ".parts"
    fetch(manifest, archive + ".parts")
    parts = read_manifest(archive + ".parts")
    with open(archive, "wb") as out:
        for i, (size, expected) in enumerate(parts):
            name = f"{base}.part{i:02}"
            if sizes.get(name) != size:
                raise ValueError(f"missing or incomplete {name}")
            part = archive + ".part"
            fetch(name, part)
            if os.path.getsize(part) != size or digest(part) != expected:
                raise ValueError(f"corrupt {name}")
            with open(part, "rb") as src:
                shutil.copyfileobj(src, out, length=1024 * 1024)
            os.unlink(part)


def candidates(history, sizes):
    """Newest first. An upload without its final manifest is not a candidate."""
    for commit in history:
        if commit + SUFFIX in sizes or commit + SUFFIX + ".parts" in sizes:
            yield commit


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
        subprocess.run(["tar", "--zstd", "-xf", archive, "-C", tmp], check=True)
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
    try:
        sizes = assets()
    except (OSError, ValueError) as e:
        print(f">> cannot list the stored builds: {e}")
        return
    history = git("rev-list", "--max-count=5000", "HEAD").split()
    for commit in candidates(history, sizes):
        skip = affected(extra.project(), changed_modules(commit))
        if present(commit, skip):
            print(f">> the project build of {commit[:8]} is already here")
            return
        with tempfile.TemporaryDirectory() as tmp:
            archive = os.path.join(tmp, "build" + SUFFIX)
            try:
                download(commit, sizes, archive)
            except (ValueError, TypeError, subprocess.CalledProcessError) as e:
                print(f">> skipping project build {commit[:8]}: {e}")
                continue
            count = install(archive, skip)
        with open(STAMP, "w") as f:
            f.write("\n".join([commit, *sorted(skip)]) + "\n")
        print(f">> installed {count} compiled modules of this project from {commit[:8]}")
        return
    print(">> no stored build of the project fits your checkout; update it from main")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--publish" and re.fullmatch("[0-9a-f]{40}", sys.argv[2]):
        publish(sys.argv[2], sys.argv[3])
        prune()
    elif sys.argv[1:] == ["--check-age"]:
        check_age(dt.datetime.now(dt.timezone.utc))
    elif len(sys.argv) == 1:
        main()
    else:
        sys.exit(__doc__)
