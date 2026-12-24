#!/usr/bin/env python3
"""In the merge queue: does a pull request change what main says without a reviewer knowing?

    scripts/queue-compare.py CHECK_DIR MAIN_DIR

A pull request that only adds proofs merges without a review (scripts/classify-pr.py), and CI
compiled only the files that it changes (scripts/light-build.py). But a new instance, name or
import in one file can change what the unchanged text of another one means, without any error.
The merge queue compiles everything, so it can tell: this compares all declarations (CHECK_DIR
is .lake/check) with those of the entry before (HEAD^1), of which this pull request is the only
difference. If one of them says something else now, this fails, the queue removes the pull
request, and the job `needs-review` asks for a review, after which it may land.

The entry before is built at the same time. This one can't land earlier, so wait until its
declarations are there (its artifact `check`; whether it passes doesn't matter here). A commit
that didn't come through the queue is compared once CI has published it (MAIN_DIR,
scripts/main-state.sh). There is no other comparison: if this can't be found out, the entry fails,
but nobody is asked for a review.

With GITHUB_OUTPUT set, writes changes=... (one line) if the pull request needs a review. Needs
`gh`, GITHUB_REF and a checkout with both parents of HEAD.
"""
import importlib.util
import json
import os
import re
import shutil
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


sys.path.insert(0, HERE)  # review-gate.py imports contributors.py
classify = load("classify-pr")
gate = load("review-gate")


class Unknown(Exception):
    """The comparison isn't possible. That says nothing about the pull request."""


def patient(f, *args):
    """f(*args), for about five minutes if it fails: GitHub sometimes doesn't answer."""
    for attempt in range(7):
        try:
            return f(*args)
        except Exception as e:
            if attempt == 6:
                raise Unknown(f"GitHub doesn't answer: {e}") from e
            time.sleep(5 * 2 ** attempt)


def run(*args):
    r = subprocess.run(["gh", *args], capture_output=True)
    if r.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args)}: {r.stderr.decode().strip()}")
    return r.stdout


def api(path):
    return json.loads(patient(run, "api", f"repos/{REPO}/{path}"))


def seen(number, head):
    """Why no comparison is needed for this commit of the pull request, or None."""
    _, state, text, _ = gate.gate(number, head)
    if state == "success" and text.startswith("no review needed: a maintainer's change"):
        return "changes no Lean file"
    if state != "success" or not text.startswith("approved by "):
        return None
    # A light build shows a reviewer nothing about the other files. Only if CI didn't call the
    # pull request `proof-only`, or the merge queue has listed the changes, did they know.
    if gate.proof_only_run(head) and not gate.asked_for_review(number):
        return None
    return f"is {text}"


def fetch(run_id, folder):
    """Download the artifact `check` of a run; False if it has none."""
    if not api(f"actions/runs/{run_id}/artifacts?name=check")["artifacts"]:
        return False
    shutil.rmtree(folder, ignore_errors=True)
    patient(run, "run", "download", str(run_id), "--repo", REPO, "--name", "check", "--dir", folder)
    return all(os.path.exists(os.path.join(folder, f)) for f in ("decls.lock", "tasks.lock"))


def before(commit, main_dir, folder, wait=WAIT):
    """The directory with the declarations of the entry before."""
    end = time.time() + 60 * wait
    while True:
        runs = api(f"actions/workflows/ci.yml/runs?event=merge_group&head_sha={commit}")["workflow_runs"]
        if any(fetch(r["id"], folder) for r in runs):
            return folder
        if runs and all(r["status"] == "completed" for r in runs):
            raise Unknown(f"the entry before ({commit[:8]}) failed before it had results")
        if not runs:
            try:
                with open(os.path.join(main_dir, "main.sha")) as f:
                    if f.read().strip() == commit:
                        return main_dir
            except FileNotFoundError:
                pass
        if time.time() > end:
            raise Unknown(f"the entry before ({commit[:8]}) has no results yet")
        print(f"waiting for the results of the entry before ({commit[:8]})", flush=True)
        time.sleep(60)
        if not runs:
            subprocess.run([os.path.join(HERE, "main-state.sh"), main_dir])


def changes(base, now, files, patterns):
    """What scripts/classify-pr.py finds between two directories with decls.lock and tasks.lock."""
    decls = [classify.read_decls(os.path.join(d, "decls.lock")) for d in (base, now)]
    goals = [classify.read_goals(os.path.join(d, "tasks.lock")) for d in (base, now)]
    return classify.reasons(files, set(), *decls, *goals, patterns)


def main(check_dir, main_dir):
    number = re.search(r"/pr-(\d+)-", os.environ["GITHUB_REF"]).group(1)
    try:
        reason = patient(seen, number, classify.git("rev-parse", "HEAD^2").strip())
        if reason:
            print(f"#{number} {reason}.")
            return 0
        with tempfile.TemporaryDirectory() as tmp:
            base = before(classify.git("rev-parse", "HEAD^1").strip(), main_dir, os.path.join(tmp, "check"))
            files = classify.git("diff", "--name-only", "--no-renames", "HEAD^1", "HEAD").splitlines()
            why = changes(base, check_dir, files, classify.owned_patterns(".github/CODEOWNERS"))
    except Unknown as e:
        print(f"::error::Can't tell if #{number} changes what other files say: {e}. That is no fault "
              "of the pull request; it can go into the queue again as it is.")
        return 1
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
