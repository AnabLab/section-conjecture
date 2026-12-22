#!/usr/bin/env python3
"""Start the required checks on merge queue branches that have none.

GitHub does not start workflows for events caused by a workflow's own token.
If scripts/enqueue.py ran with that token, the queue would wait in vain for
`build` and `review`; workflow_dispatch is exempt from the rule, so this script
starts both workflows on the queue branch. A branch younger than a minute is
left alone, because its checks may be about to start.
"""
import json
import os
import subprocess
import sys
import time

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
WORKFLOWS = {"build": "ci.yml", "review": "merge-group-gate.yml"}


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def branches():
    out = gh("api", f"repos/{REPO}/git/matching-refs/heads/gh-readonly-queue/main/")
    return {r["ref"].removeprefix("refs/heads/"): r["object"]["sha"] for r in json.loads(out)}


def missing(sha):
    runs = json.loads(gh("api", f"repos/{REPO}/actions/runs?head_sha={sha}&per_page=100"))["workflow_runs"]
    started = {os.path.basename(r["path"].split("@")[0]) for r in runs}
    return [w for w in WORKFLOWS.values() if w not in started]


def main(wait=60):
    idle = {b: sha for b, sha in branches().items() if missing(sha)}
    if not idle:
        return 0
    time.sleep(wait)
    now = branches()
    for branch, sha in idle.items():
        if now.get(branch) != sha:
            continue
        for workflow in missing(sha):
            gh("workflow", "run", workflow, "--repo", REPO, "--ref", branch)
            print(f"started {workflow} on {branch}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
