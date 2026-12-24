#!/usr/bin/env python3
"""In the merge queue: does a pull request that nobody reviewed change what main says?

    scripts/queue-compare.py CHECK_DIR FALLBACK_DIR

A pull request that only adds proofs merges without a review (scripts/classify-pr.py), and CI
compiled only the files that it changes (scripts/light-build.py). But a new instance, name or
import in one file can change what the unchanged text of another one means, without any error.
The merge queue compiles everything, so it can tell: this compares all declarations (CHECK_DIR
is .lake/check) with those of the entry before (HEAD^1), of which this pull request is the only
difference. If one of them says something else now, this fails, the queue removes the pull
request, and the job `needs-review` asks for a review, after which it may land.

The entry before may still be running. This one can't land earlier, so wait for it. If it has no
results, compare with the published state of main (FALLBACK_DIR, scripts/main-state.sh).

With GITHUB_OUTPUT set, writes changes=... (one line) if it fails. Needs `gh`, GITHUB_REF and a
checkout with HEAD^1.
"""
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
WAIT = 60  # minutes


def load(name):
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


classify = load("classify-pr")


def gh(*args):
    for attempt in range(4):  # GitHub sometimes doesn't answer
        r = subprocess.run(["gh", *args], capture_output=True)
        if r.returncode == 0:
            return r.stdout
        time.sleep(5 * attempt)
    raise RuntimeError(f"gh {' '.join(args)}: {r.stderr.decode().strip()}")


def reviewed(statuses):
    """Whether somebody approved the pull request, or it changes no Lean file. `statuses` of its
    head commit, newest first; the descriptions are those of scripts/review-gate.py."""
    text = next((s["description"] or "" for s in statuses if s["context"] == "review"), "")
    return text.startswith(("approved by ", "no review needed: a maintainer's change"))


def state_of(commit, folder, wait=WAIT):
    """Fetch the results of the merge queue's run for this commit; False if it has none."""
    query = f"repos/{REPO}/actions/workflows/ci.yml/runs?event=merge_group&head_sha={commit}"
    end = time.time() + 60 * wait
    while True:
        runs = json.loads(gh("api", query))["workflow_runs"]
        if any(r["conclusion"] == "success" for r in runs):
            run = next(r["id"] for r in runs if r["conclusion"] == "success")
            gh("run", "download", str(run), "--repo", REPO, "--name", "check", "--dir", folder)
            return True
        if all(r["status"] == "completed" for r in runs) or time.time() > end:
            return False
        print(f"waiting for the results of the entry before ({commit[:8]})", flush=True)
        time.sleep(20)


def changes(base, now, files, patterns):
    """What scripts/classify-pr.py finds between two directories with decls.lock and tasks.lock."""
    decls = [classify.read_decls(os.path.join(d, "decls.lock")) for d in (base, now)]
    goals = [classify.read_goals(os.path.join(d, "tasks.lock")) for d in (base, now)]
    return classify.reasons(files, set(), *decls, *goals, patterns)


def main(check_dir, fallback_dir):
    number = re.search(r"/pr-(\d+)-", os.environ["GITHUB_REF"]).group(1)
    head = json.loads(gh("api", f"repos/{REPO}/pulls/{number}"))["head"]["sha"]
    if reviewed(json.loads(gh("api", f"repos/{REPO}/commits/{head}/statuses?per_page=100"))):
        print(f"#{number} has a review, or changes no Lean file.")
        return 0
    with tempfile.TemporaryDirectory() as before:
        if state_of(classify.git("rev-parse", "HEAD^1").strip(), before):
            files = classify.git("diff", "--name-only", "--no-renames", "HEAD^1", "HEAD").splitlines()
            why = changes(before, check_dir, files, classify.owned_patterns(".github/CODEOWNERS"))
        else:
            print("The entry before has no results. Comparing with the published state of main.")
            why, _ = classify.compare(fallback_dir, check_dir)
    if not why:
        print(f"#{number} changes no statement or definition, and adds no open goal.")
        return 0
    print(f"::error::#{number} needs a review after all, because in the whole project it")
    print("\n".join(f"  - {w}" for w in why))
    if os.environ.get("GITHUB_OUTPUT"):
        short = "; ".join(why[:10]) + (f"; and {len(why) - 10} more" if len(why) > 10 else "")
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(f"changes={' '.join(short.split())[:3000]}\npr={number}\n")
    return 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
