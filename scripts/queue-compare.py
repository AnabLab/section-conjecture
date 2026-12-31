#!/usr/bin/env python3
"""In the merge queue: does a pull request change what files say that it doesn't touch?

    scripts/queue-compare.py CHECK_DIR MAIN_DIR

A new instance, name or import in one file can change what the unchanged text of another one
means, without any error. The merge queue compiles everything, so it can tell: this compares all
declarations (CHECK_DIR is .lake/check) with those of the entry before (HEAD^1), of which this
pull request is the only difference. It always does, because an approval doesn't tell what the
reviewer knew about other files, and CI may have compiled only the changed ones
(scripts/light-build.py).

If something differs, this fails, the queue removes the pull request, and the job `needs-review`
lists the changes in a comment and asks for a review. After that, the pull request passes here if
  * it is approved, and only declarations of files that it touches differ (a reviewer sees these
    files, and they are never left out of a light build), or
  * the approval came after a comment that listed exactly the changes in the other files. The
    comment has a fingerprint of them, and scripts/review-gate.py ignores earlier approvals.
A pull request without a review passes only if nothing differs. For a maintainer's change of
scripts, pins or documentation, which needs no review, this only prints the changes.

The entry before is built at the same time. This one can't land earlier, so wait until its
declarations are there (its artifact `check`; whether it passes doesn't matter here). A commit
that didn't come through the queue is compared once CI has published it (MAIN_DIR,
scripts/main-state.sh). There is no other comparison: if this can't be found out, the entry fails,
but nobody is asked for a review.

With GITHUB_OUTPUT set, writes changes=... and fingerprint=... if the pull request needs a review.
Needs `gh`, GITHUB_REF and a checkout with both parents of HEAD.
"""
import hashlib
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
WAIT = 150  # minutes. An entry that gives up is removed, and all behind it start again. The job may take 300.
MAINTENANCE = "no review needed: a maintainer's change"  # as scripts/review-gate.py says


def load(name):
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


sys.path.insert(0, HERE)  # review-gate.py imports contributors.py
classify = load("classify-pr")
gate = load("review-gate")


class Unknown(RuntimeError):
    """The comparison isn't possible. That says nothing about the pull request."""


def patient(f, *args):
    """f(*args), for about five minutes if it fails: GitHub sometimes doesn't answer."""
    for attempt in range(7):
        try:
            return f(*args)
        except Exception as e:
            if attempt == 6 or gate.contributors.rate_limited(e):
                raise Unknown(str(e)) from e
            time.sleep(5 * 2 ** attempt)


def run(*args):
    r = subprocess.run(["gh", *args], capture_output=True)
    if r.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args)}: {r.stderr.decode().strip()}")
    return r.stdout


def api(path):
    return json.loads(patient(run, "api", f"repos/{REPO}/{path}"))


def review(number, head):
    """Why the pull request may land at this commit (scripts/review-gate.py)."""
    _, state, text, _ = gate.gate(number, head)
    if state == "success":
        return text
    # It could land when it entered the queue. Either GitHub didn't answer a question of the
    # gate, which then says no, or the review has changed. So ask again, and then give up.
    gate.contributors._github.clear()
    gate._change.clear()
    raise RuntimeError(f"its review is {state}: {text}")


def fetch(run_id, folder):
    """Download the artifact `check` of a run; False if it has none."""
    if not api(f"actions/runs/{run_id}/artifacts?name=check")["artifacts"]:
        return False
    shutil.rmtree(folder, ignore_errors=True)
    patient(run, "run", "download", str(run_id), "--repo", REPO, "--name", "check", "--dir", folder)
    return all(os.path.exists(os.path.join(folder, f)) for f in ("decls.lock", "tasks.lock"))


def before(commit, main_dir, folder, deadline):
    """The directory with the declarations of the entry before."""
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
        if time.monotonic() >= deadline:
            raise Unknown(f"the entry before ({commit[:8]}) has no results yet")
        print(f"waiting for the results of the entry before ({commit[:8]})", flush=True)
        time.sleep(60)
        if not runs:
            subprocess.run([os.path.join(HERE, "main-state.sh"), main_dir])


def read(folder):
    return (classify.read_decls(os.path.join(folder, "decls.lock")),
            classify.read_goals(os.path.join(folder, "tasks.lock")))


def changes(base, now, files, patterns):
    """What scripts/classify-pr.py finds between two directories with decls.lock and tasks.lock."""
    (old, old_goals), (new, new_goals) = read(base), read(now)
    return classify.reasons(files, set(), old, new, old_goals, new_goals, patterns)


def elsewhere(base, now, files):
    """The changes in files that the pull request doesn't touch, and a fingerprint of them, which
    contains what the declarations say now."""
    touched = {classify.module(f) for f in files if f.endswith(".lean")}
    old, new = read(base)[0], read(now)[0]
    old = {name: decl for name, decl in old.items() if decl[0] not in touched}
    found = classify.reasons([], set(), old, new, set(), set(), [])
    # A line is "changes theorem NAME".
    text = "".join(f"{line}\t{new.get(line.split(' ', 2)[2], ('',) * 4)[3]}\n" for line in sorted(found))
    return found, hashlib.sha256(text.encode()).hexdigest()[:16]


def objections(text, listed, all_changes, other, fingerprint):
    """The changes that a reviewer has to look at. `text`: what scripts/review-gate.py says;
    `listed`: the fingerprint in the last comment that asked for a review, or "" ."""
    if text.startswith(MAINTENANCE):
        return []
    if text.startswith("approved by "):
        return other if other and fingerprint != listed else []
    return all_changes


def main(check_dir, main_dir):
    number = int(re.search(r"/pr-(\d+)-", os.environ["GITHUB_REF"]).group(1))
    text = ""
    # A quota reset must not start a second 150-minute wait for the same entry.
    deadline = time.monotonic() + 60 * WAIT

    def compare(number):
        # After a quota reset, recheck even the review: it may have changed in the meantime.
        nonlocal text
        text = ""
        try:
            with tempfile.TemporaryDirectory() as tmp:
                base = before(classify.git("rev-parse", "HEAD^1").strip(), main_dir, os.path.join(tmp, "check"), deadline)
                files = classify.git("diff", "--name-only", "--no-renames", "HEAD^1", "HEAD").splitlines()
                found = changes(base, check_dir, files, classify.owned_patterns(".github/CODEOWNERS"))
                other, fingerprint = elsewhere(base, check_dir, files)
        finally:
            # An approval may arrive during the wait for the preceding entry. Even if
            # that wait failed, we need the current verdict for the maintenance exception.
            text = patient(review, number, classify.git("rev-parse", "HEAD^2").strip())
        listed = patient(gate.asked_for_review, number)[1]
        return listed, found, other, fingerprint

    try:
        listed, found, other, fingerprint = gate.queue_check(number, compare)
    except Unknown as e:
        maintenance = text.startswith(MAINTENANCE)
        print(f"::{'warning' if maintenance else 'error'}::Can't find out whether #{number} changes "
              f"what other files say: {e}")
        return 0 if maintenance else 1
    print(f"#{number}: {text}. In files that it doesn't touch, it changes {len(other) or 'nothing'}"
          + (" declarations:" if other else "."))
    for line in other:
        print(f"  - {line}")
    why = objections(text, listed, found, other, fingerprint)
    if not why:
        return 0
    print(f"::error::#{number} needs a review of what it does in the whole project:")
    print("\n".join(f"  - {line}" for line in why))
    if os.environ.get("GITHUB_OUTPUT"):
        short = "; ".join(why[:50]) + (f"; and {len(why) - 50} more" if len(why) > 50 else "")
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(f"changes={' '.join(short.split())[:9000]}\nfingerprint={fingerprint}\n")
    return 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
