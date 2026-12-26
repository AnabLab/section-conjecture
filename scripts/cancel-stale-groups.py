#!/usr/bin/env python3
"""Cancel CI runs of merge groups that no longer exist.

    python3 scripts/cancel-stale-groups.py [--dry-run]

When a pull request leaves the merge queue, GitHub builds new groups for everything
behind it, but lets the runs of the old groups go on. Nothing waits for their results,
and they occupy the machines that the new groups need. A group exists as long as its
branch `gh-readonly-queue/...` does. The group that has just landed on main has lost
its branch too; its run may still be storing the build, so it is left alone.
"""
import json
import os
import subprocess
import sys

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")


def api(path, *args):
    out = subprocess.run(["gh", "api", f"repos/{REPO}/{path}", *args], check=True,
                         capture_output=True, text=True).stdout
    return json.loads(out) if out.strip() else None


def mainline(count=40):
    """The newest commits of main itself, without those that came in with a merged branch."""
    commits = api("commits?sha=main&per_page=100")  # main's head comes first
    known = {c["sha"]: c for c in commits}
    out, sha = [], commits[0]["sha"]
    while len(out) < count:
        out.append(sha)
        parents = (known.get(sha) or api(f"git/commits/{sha}"))["parents"]
        if not parents:
            break
        sha = parents[0]["sha"]
    return out


def stale(runs, branches, landed):
    """The runs whose group is gone and hasn't landed."""
    return [r for r in runs if r["head_branch"].startswith("gh-readonly-queue/")
            and r["head_branch"] not in branches and r["head_sha"] not in landed]


def main(argv):
    # The runs come first: then a group in this list that still exists has its branch below.
    runs = [r for s in ("in_progress", "queued")
            for r in api(f"actions/runs?event=merge_group&status={s}&per_page=100")["workflow_runs"]]
    if not runs:
        return 0
    refs = api("git/matching-refs/heads/gh-readonly-queue/")
    branches = {r["ref"].removeprefix("refs/heads/") for r in refs}
    # Only a missing branch needs the history check. It may have just landed.
    if all(r["head_branch"] in branches for r in runs):
        return 0
    landed = set(mainline())
    for r in stale(runs, branches, landed):
        print(f"{r['name']} {r['id']} for {r['head_branch']}: its merge group no longer exists")
        if "--dry-run" not in argv:
            try:
                api(f"actions/runs/{r['id']}/cancel", "-X", "POST")
            except subprocess.CalledProcessError as e:  # finished meanwhile
                print(f"  not cancelled: {e.stderr.strip()}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
