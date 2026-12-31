# Clean build rehearsal

In **Actions → Clean build rehearsal → Run workflow**, choose `main` at a quiet time.
This manual run uses main's packed dependencies and starts with no project outputs.
It has read-only repository permissions. It writes only run summaries and temporary
GitHub Actions artifacts. It never updates releases, shared caches or the merge queue.

**What to expect.** Allow an estimated 15–18 hours with two workers, including
about two hours for the longest batch. The build runs in ten waves. Each worker
builds a batch whose project imports are in that batch or an earlier wave.
Empty batches skip setup.
Workers verify the run, main commit, size, SHA-256 and allowed files before using
a checkpoint. The last job runs an untargeted `lake build` to finish the project.
Check the job summaries for build time, uncompressed sizes, checkpoint download
totals and the size of the final compressed archive. The final archive is discarded.
If Lake rebuilds any earlier modules, the job fails and names examples. Compare
the dependency tag and index digest in the setup logs across the affected waves.

**Resume.** Workers poll every five minutes during setup and compilation and
check between downloads. Each poll checks queued merge runs and samples up to
five active runs. When a worker sees a merge job waiting over five minutes for a
runner, it yields. A failed rehearsal on the main commit is expected in this case.
After the queue clears, use
[Re-run failed jobs](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/re-run-workflows-and-jobs)
on that run. An interrupted batch starts over. Every job needs all previous waves.
**Start the final job within three days of the first checkpoint upload.**
Leave time to download it before it expires. If checkpoints expired, start a
fresh run. Investigate any validation error before retrying.

**Stop.** Cancel the active run and any pending run in Actions. To prevent new
dispatches, choose **… → Disable workflow** on the workflow page. No other
workflow depends on it.
