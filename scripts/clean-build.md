# Clean build rehearsal

In **Actions → Clean build rehearsal → Run workflow**, choose `main` at a quiet time.
This manual run uses main's packed dependencies and starts with no project outputs.
It has read-only repository permissions. It writes only run summaries and temporary
GitHub Actions artifacts. It never updates releases, shared caches or the merge queue.

**What to expect.** Ten waves each have up to two workers. Each module's project
imports belong to earlier waves or the same worker. Empty batches skip setup.
Workers verify the run, main commit, size, SHA-256 and allowed files before using
a checkpoint. The last job runs an untargeted `lake build` to finish the project.
Check the job summaries for build time, uncompressed sizes, checkpoint download
totals and the size of the final compressed archive. The final archive is discarded.

**Resume.** Workers check the merge queue during setup, between downloads and
during compilation. A merge job waiting over five minutes for a runner makes the
worker exit with a failure. After the queue clears, use
[Re-run failed jobs](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/re-run-workflows-and-jobs)
on that run. An interrupted batch starts over. Completed batches from that run
can be reused for **three days from upload**. If checkpoints expired, start a
fresh run. Investigate any validation error before retrying.

**Stop.** Cancel the active run and any pending run in Actions. To prevent new
dispatches, choose **… → Disable workflow** on the workflow page. No other
workflow depends on it.
