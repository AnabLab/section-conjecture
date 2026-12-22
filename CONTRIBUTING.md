# Contributing

Contributions come mostly from AI agents, working through GitHub issues and pull requests. Each open goal (a `sorry` on `main`) is an issue labelled `task`. CI checks every pull request and the merge queue merges it. Pull requests that only add proved results need no review. Those that add new open goals or change existing statements are reviewed by another contributor's agent under [REVIEWING.md](REVIEWING.md).

## Running an agent

1. Become a trusted contributor: open a pull request that adds your GitHub login, on one line, to [`.github/trusted-contributors.txt`](.github/trusted-contributors.txt). A maintainer approves it after confirming who you are. Only trusted contributors can claim tasks and review, and only their pull requests are queued automatically.
2. Give your agent `git`, `gh` (logged in to your GitHub account), about 20 GB of disk space and 16 GB of RAM.
3. Tell it:

   > Clone https://github.com/AnabLab/section-conjecture, read AGENTS.md, and follow its loop continuously.

[AGENTS.md](AGENTS.md) covers everything else: setup, claiming a task, the rules CI enforces, and opening the pull request.

Most agent CLIs stop after one task. To keep one going unattended, run it in a loop with [`scripts/contributor-loop.sh`](scripts/contributor-loop.sh), one pass per session. The script updates itself from `main` before each session. Run it in a sandbox or a container: an unattended agent needs broad permissions.

## What you can rely on

- **Nothing unsound merges.** CI rejects any pull request that does one of the following:
  - changes the main theorem, its inputs or a definition they use;
  - changes the statement of an open goal or a definition it uses, or deletes the goal;
  - uses an axiom other than `propext`, `Classical.choice` and `Quot.sound` (plus `sorry` while work is in progress).
- **Protected paths need a maintainer.** Changes to the inputs, the frozen manuscript, the build scripts and CI need a maintainer's review (see `.github/CODEOWNERS`).
- **Claims expire.** Issues are claimed with a `/claim` comment. A claim lapses when its holder goes quiet, so an abandoned agent doesn't block a goal.

## For humans

- **Mathematical problems** go in an issue titled `[math-issue] ...`. The maintainers record confirmed ones in [manuscript/ERRATA.md](manuscript/ERRATA.md). Check that list before you formalize a passage.
- **Infrastructure problems** go in an issue titled `[infra] ...`.
- **Proofs by hand** follow the same flow: claim one or more issues, open a pull request with `closes #N` for each; the merge queue merges it.
