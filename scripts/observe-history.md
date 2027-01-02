# Repeat the compiler comparison

Start **Actions → Compiler compatibility sample → Run workflow** on `main` after review.
Only this manual run uses the fixed sample. There are two jobs, no pull request comments,
no uploads and no change to the merge rules. Stop it with **Cancel workflow**.

- Job 0 repeats the 50 files of run 53197390518, attempt 2, at `e4f5837ac`.
- Job 1 tests 86 Lean files from the 30 latest merge commits on main through
  #5943 whose pull requests passed `proof-only`. It reads each file at the
  corresponding merge commit. Each merge counts once in the percentages.
  Pull requests merged inside another one do not count separately.

The list in [observer-files.txt](observer-files.txt) records the pull request number
(or `sample`), merge commit and path under each build commit. The build lines pin the
published part list by SHA-256 and give the sizes of its parts in order. Some merges
have no stored build of their own. Before measuring, each job checks main's history,
the changed file lists, dependency pins and transitive project imports. A build with
different inputs stops the run. The three builds share the same toolchain and package
versions. The newer Stacks patch adds support for further modules.

The jobs use the observer from the selected main revision and its packed dependencies.
They download each ordinary project build into a separate temporary directory and
verify the manifest and parts before unpacking. If an archive expires, update the
build and manifest pins to an equivalent published build and repeat the input checks.
Keep the original merge commits. To repeat on a trusted checkout with dependencies
installed and main's history since 27 December 2026, run
`lake env python3 scripts/observe-history.py 0` and then replace `0` with `1`.

## Reading the two summaries

The headlines show the review count and share by file in job 0 and by merge
in job 1. For a merge to pass, every file must pass both ways. **Review**
means this check does not recognize a construct. It implies no fault in the
contribution.
On these trusted revisions the observer continues through unfamiliar syntax
inside ordinary declarations. It logs each occurrence with its line number.
Observations after an unlisted tactic can depend on that tactic's result.
An error later in the file still counts as a disagreement if ordinary Lean
passed. Check the earlier review lines for context. A pass requires all three
phase timings, the completion marker and no review lines.

The syntax check recognizes the `sorry` tactic as a placeholder. The separate
proof checks still track open goals. A local notation inside
`set_option quotPrecheck false in` still requires review.
Unsupported commands, options, attributes, deriving clauses and notation
registrations still stop observation of that file.

**Observer disagreed** means ordinary Lean passed and the observer reported
a parse, import or elaboration error. **Not measured** means the comparison
was incomplete, for example because of an ordinary Lean error, a timeout,
a forced kill or missing resource figures. Both outcomes make the job red.
For a merge, observer disagreed takes priority, followed by not measured,
review and passed. The summary counts each reason once per file or merge
classified as review. See the logs for individual measurements, including
cases where a file stopped early.

Wall time, user and system CPU time and major page faults are totals. Memory is
the largest per-process peak. Forced kills have no usable figures. The median
difference uses paired passes only. Observed time includes running the observer
and skips most compilation. The order alternates to share the effect of
filesystem caching. Inspection time is included in command time. The comparison
measures compatibility.
