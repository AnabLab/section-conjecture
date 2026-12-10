# Collaborative research template

A GitHub template for discussing a research problem, stating it in words and Lean, and developing the mathematics in issues and pull requests.

[Open the example page](https://anablab.github.io/project-template/) to compare the words and Lean side by side. Start in [INSTRUCTIONS.md](INSTRUCTIONS.md) or direct your agent to [AGENTS.md](AGENTS.md).

Prose uses [CC BY 4.0](LICENSES/CC-BY-4.0.txt); code uses [Apache 2.0](LICENSES/Apache-2.0.txt).

## Start a project from this template

Choose **Use this template → Create a new repository** on GitHub. Replace the example statement, Lean modules, and prompts. Update the source paths in `index.html` and in the contributor instructions. Pair each mathematical section of `STATEMENT.md` with its declaration by placing “Lean: `DeclarationName`” under its heading. Define an open conjecture as a proposition. A target without a recorded proof is shown as “Statement only”; projects can set `data-open-label` to “Open conjecture”. To preview locally, serve the repo with `python3 -m http.server`.

GitHub copies the files. A repository administrator also needs to configure these settings in the new repository:

1. Under **Settings → Pages**, choose **GitHub Actions**. Restrict the `github-pages` deployment environment to `main`. The checked main branch publishes the page.
2. Under **Settings → Actions → General**, use read-only default workflow permissions. Leave workflow approval of pull requests disabled.
3. Set the maintainer in `.github/CODEOWNERS` to an account or team with write access. Protect changes to the workflows, CODEOWNERS itself, scripts used by checks, toolchain and Lake configuration. Add any new check inputs to this list.
4. Enable squash merging and auto-merge. Create an active branch ruleset for `main` with no bypass actors. Require a PR, one approval, code-owner approval on owned files, dismissal of stale approvals, and resolved conversations. Block force pushes and deletions. Require **Check project** from GitHub Actions and require the merge queue, using squash.
5. Try a contribution through a fork or branch. Verify that a failing Lean build blocks it, an independent reviewer can approve a corrected revision, the queue runs **Check project** on the combined revision, and Pages publishes the merged source. Someone with write access may need to authorize a first-time contributor's fork workflow.

The previous experiments and their review histories are in [experiment-project-template](https://github.com/AnabLab/experiment-project-template) and [experiment-toolkit](https://github.com/AnabLab/experiment-toolkit).
