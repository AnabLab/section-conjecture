"""Publish one revision of main's checks and read it back as a unit.

The two producers stage independent snapshots. Only the serialized job edits
the release description. It selects by first-parent history, not job order.
"""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
TAG = "check-main"
LABEL = "main-state-v2"
NAME = re.compile(r"check-([0-9a-f]{40})\.tar\.gz")
ENTRY = re.compile(r"([0-9a-f]{40}) ([0-9a-f]{64})")
FILES = {"tasks.lock", "decls.lock", "sorries.json", "main.sha"}
LIMIT = 64 << 20


def gh(*args):
    return subprocess.check_output(["gh", *args], timeout=90)


def api(path):
    return json.loads(gh("api", f"repos/{REPO}/{path}"))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def description(entries):
    lines = "\n".join(f"{sha} {checksum}" for sha, checksum in entries)
    return f"Open goals on main at {entries[0][0]}\n\n<!-- {LABEL}\n{lines}\n-->"


def pointer(body):
    match = re.search(r"<!-- " + LABEL + r"\n(.*?)\n-->", body or "", re.S)
    if match:
        lines = match[1].splitlines()
        if 1 <= len(lines) <= 2 and all(ENTRY.fullmatch(line) for line in lines):
            return [tuple(line.split()) for line in lines]
    return []


def unpack(data, sha):
    files = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        for entry in archive:
            if (entry.name not in FILES or entry.name in files or not entry.isfile()
                    or not 0 <= entry.size <= LIMIT):
                raise ValueError("Unexpected main bundle member")
            files[entry.name] = archive.extractfile(entry).read()
    if (files.keys() != FILES or files["main.sha"] != (sha + "\n").encode()
            or not files["decls.lock"] or not isinstance(json.loads(files["sorries.json"]), list)):
        raise ValueError("Incomplete or inconsistent main bundle")
    return files


def download(sha, checksum):
    data = gh("release", "download", TAG, "--repo", REPO, "--pattern", f"check-{sha}.tar.gz",
              "--output", "-")
    if digest(data) != checksum:
        raise ValueError("Main bundle checksum mismatch")
    return data, unpack(data, sha)


def current():
    """None only during migration or when the description needs repair."""
    entries = pointer(api(f"releases/tags/{TAG}")["body"])
    for entry in entries:
        try:
            return download(*entry)[1]
        except (subprocess.SubprocessError, ValueError, OSError, EOFError, tarfile.TarError):
            print(f"Unavailable main bundle {entry[0]}", file=sys.stderr)
    if entries:
        raise ValueError("No verified main bundle available")


def catalog(*, starters=False):
    release = api(f"releases/tags/{TAG}")
    files = {}
    page = 1
    while True:
        batch = api(f"releases/{release['id']}/assets?per_page=100&page={page}")
        files.update((a["name"], a) for a in batch
                     if a["state"] == "uploaded" or (starters and a["state"] == "starter"))
        if len(batch) < 100:
            return release["body"], files
        page += 1


def ensure_release():
    try:
        gh("release", "view", TAG, "--repo", REPO, "--json", "id")
    except subprocess.CalledProcessError:
        try:
            gh("release", "create", TAG, "--repo", REPO, "--prerelease",
               "--title", "Open goals on main", "--notes", "pending")
        except subprocess.CalledProcessError:
            # Another staging job may have created it first.
            gh("release", "view", TAG, "--repo", REPO, "--json", "id")


def delete_asset(asset_id):
    gh("api", "--method", "DELETE", f"repos/{REPO}/releases/assets/{asset_id}")


def stage(folder, sha):
    """Never overwrite a per-commit bundle, including on a retry."""
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise ValueError("Expected a commit ID")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp, f"check-{sha}.tar.gz")
        with tarfile.open(path, "w:gz") as archive:
            for name in sorted(FILES):
                if name == "main.sha":
                    data = (sha + "\n").encode()
                else:
                    member = folder / name
                    if member.is_symlink() or not member.is_file() or member.stat().st_size > LIMIT:
                        raise ValueError(f"Expected a regular {name}")
                    data = member.read_bytes()
                info = tarfile.TarInfo(name)
                info.size = len(data)
                archive.addfile(info, io.BytesIO(data))
        expected = unpack(path.read_bytes(), sha)
        ensure_release()
        upload = ("release", "upload", TAG, "--repo", REPO, f"{path}#{LABEL}")
        try:
            gh(*upload)
        except subprocess.CalledProcessError:
            existing = catalog(starters=True)[1].get(path.name)
            if not existing:
                raise
            if existing["state"] == "starter":
                # GitHub can leave an empty asset after an interrupted upload.
                delete_asset(existing["id"])
                gh(*upload)
                return
            if existing["label"] != LABEL:
                raise
            if download(sha, existing["digest"].removeprefix("sha256:"))[1] != expected:
                raise ValueError("Conflicting results for one commit")


def select(history, files, old):
    """Select by first-parent order. Only a matching staged asset backs a pointer."""
    old = [(sha, checksum) for sha, checksum in old
           if (item := files.get(f"check-{sha}.tar.gz")) and item["label"] == LABEL
           and item["digest"] == "sha256:" + checksum]
    entries = []
    for sha in history:
        item = files.get(f"check-{sha}.tar.gz")
        if item and item["label"] == LABEL:
            checksum = (item["digest"] or "").removeprefix("sha256:")
            if not ENTRY.fullmatch(f"{sha} {checksum}"):
                raise ValueError("Missing asset digest")
            entries.append((sha, checksum))
            if len(entries) == 2:
                break
    if not entries:
        raise ValueError("No staged bundle on main")
    if old:
        # An older checkout must not roll back a newer, staged publication.
        if old[0][0] not in history:
            raise ValueError("Published revision outside main history")
        if entries[0] != old[0]:
            return [entries[0], old[0]]
        if len(old) == 2 and old[1][0] in history and old[1] != old[0]:
            return old
    return entries


def keep_copies(files, archive, data):
    """Check all three older download links, even on a rerun of the same revision."""
    with tempfile.TemporaryDirectory() as tmp:
        for name, content in [("check.tar.gz", archive), ("tasks.lock", data["tasks.lock"]),
                              ("sorries.json", data["sorries.json"])]:
            if files.get(name, {}).get("digest") == "sha256:" + digest(content):
                continue
            path = Path(tmp, name)
            path.write_bytes(content)
            gh("release", "upload", TAG, "--repo", REPO, str(path), "--clobber")


def expired(files, entries):
    protected = {sha for sha, _ in entries}
    bundles = [v for name, v in files.items() if NAME.fullmatch(name)]
    for item in sorted(bundles, key=lambda v: v["created_at"], reverse=True)[100:]:
        if NAME.fullmatch(item["name"])[1] not in protected:
            yield item["id"]


def promote(history):
    body, files = catalog()
    old = pointer(body)
    entries = select(history, files, old)
    sha = entries[0][0]
    archive, data = download(*entries[0])
    if description(entries) != body:
        if len(entries) == 2 and entries[1] not in old:
            download(*entries[1])  # rebuilding a missing description
        # One final pointer write after validation. All later work is retryable.
        gh("release", "edit", TAG, "--repo", REPO, "--notes", description(entries))
    keep_copies(files, archive, data)
    return sha, data, expired(files, entries)


def publish_main():
    history = subprocess.check_output(["git", "rev-list", "--first-parent", "HEAD"], text=True).split()
    sha, data, obsolete = promote(history)
    # Sync with the sources at the chosen revision, keeping main's scripts.
    subprocess.run(["git", "restore", "--source", sha, "--worktree", "--",
                    "SectionConjecture", "SectionConjecture.lean"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp, "sorries.json")
        path.write_bytes(data["sorries.json"])
        subprocess.run([sys.executable, "scripts/sync-issues.py", path, sha], check=True)
    for asset_id in obsolete:
        try:
            delete_asset(asset_id)
        except (subprocess.SubprocessError, OSError):
            print(f"::warning::Could not remove old check-main asset {asset_id}", file=sys.stderr)


if __name__ == "__main__":
    if sys.argv[1:] == ["stage"]:
        stage(Path(".lake/check"), os.environ["GITHUB_SHA"])
    elif sys.argv[1:] == ["promote"]:
        publish_main()
    elif len(sys.argv) == 3 and sys.argv[1] == "read":
        files = current()
        if files is None:
            sys.exit(3)
        for name, data in files.items():
            Path(sys.argv[2], name).write_bytes(data)
    else:
        sys.exit("Expected stage, promote or read DIR")
