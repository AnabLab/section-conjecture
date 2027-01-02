# Clean build

GitHub-hosted runners compile the project from source and earlier results of this workflow.
They use main's packed dependencies. The optional release `clean-builds` uses the same format as
`project-builds`. It is **on trial**. Contributors and CI continue to use the ordinary release.

**Start it** in **Actions → Clean build → Run workflow** on `main`. `cold` compiles everything, otherwise the run
starts from the newest clean build among main's ancestors. Even with `cold` off, a first run or a new
toolchain can take about 14 hours. Leave `publish` off for a trial.
Wait for `project-builds` to list the same commit before selecting `publish`. Without it, planning
stops a publishing run and warns on a trial. Comparison still requires that archive.
If the archive never appears, rerun `queue-run` for that commit or use the next merge.
If no module needs compiling, the run ends after planning. Otherwise `publish` uploads the
parts, checks their sizes and digests on GitHub and makes the signed list available last.

| Job | What it does | Rights |
|---|---|---|
| `plan` | finds the earlier clean build, and GitHub confirms that this workflow signed it on main for that commit | read |
| `wave1-0`–`wave12-1` | two workers compile batches of about 75 minutes, only if there is that much to do | read |
| `finish` | compiles the rest, and `lake build` without targets checks that nothing is missing | read |
| `validate` | on a fresh runner without Lean, takes the compiled modules from these jobs and all others from the earlier build, checks names, sizes and digests, and writes one archive | read |
| `compare` | requires the ordinary build of this commit and compares every file with it and any existing clean build | read |
| `publish` | uploads the numbered parts, signs the list of their digests and uploads it last | write to releases, sign |

Every worker reports its artifact ID and digest. Later jobs check both. Validation computes
the assignments again from the planned base and the checked-out sources.

The planner reuses modules whose source and transitive project imports are unchanged. A new Lean
version or a change to the Lake manifest forces a cold run. Changes to compatibility patches may
require a manual cold run if Lake recompiles an earlier module.

**What to expect.** A cold build takes about 14 hours with two workers. An increment takes about 20 minutes plus
compilation time. Workers look every five minutes if a job of the merge queue has waited over five minutes for a runner.
Then they stop, and the run fails. That is expected.

**If a run fails**

- *The merge queue is busy.* Use **Re-run failed jobs** later. An interrupted batch starts over. Finished ones stay.
  Start validation within three days of the first checkpoint. The validated artifact lasts one day.
  If an artifact expires, start a new run.
- *Lake rebuilt earlier modules.* Check for changes in dependencies and try a cold run.
- *Missing ordinary build.* Wait for the ordinary archive of this revision and re-run failed jobs.
- *Files differ* (`compare`). Nothing is published. Investigate the files in the summary. The comparison
  ignores the initial compiler command in Lake traces and known leftovers in ordinary builds.
- *Attestation verification* (`plan`). Ask a maintainer to investigate before using that build.
- *The waves don't cover the project.* Add both jobs for another wave, extend the lists of prerequisites and raise `WAVES` in `clean-build.py`.

**Verify a build.** Download the `.parts` file and check its attestation with the GitHub CLI.
Replace `COMMIT` with the full commit ID.

    gh attestation verify COMMIT.tar.zst.parts --repo AnabLab/section-conjecture --source-digest COMMIT \
      --deny-self-hosted-runners --source-ref refs/heads/main --signer-workflow AnabLab/section-conjecture/.github/workflows/clean-build.yml

Check each numbered part against the corresponding byte count and SHA-256 digest in the list, starting at 00.

**Keep the batches balanced.** Modules absent from `clean-build-times.txt` count as 10 seconds each.
If waves differ by more than half an hour, download the cold run's job logs and run
`python3 scripts/clean-lane.py times LOG... > scripts/clean-build-times.txt`.

**Stop it** with **… → Disable workflow** on the workflow's page, and cancel what runs. Nothing depends on it.
