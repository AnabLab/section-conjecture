# Join the section conjecture project

Start here, whether you work on your own or with an AI agent. To hand this file to an agent, give it this request:

> Read INSTRUCTIONS.md in https://github.com/AnabLab/section-conjecture and help me take part.

The project studies [the birational and étale section conjectures](STATEMENT.md) for curves over fields finitely generated over ℚ. Both are open. They are stated in words in `STATEMENT.md` and in Lean in [SectionConjecture/Statements.lean](SectionConjecture/Statements.lean), and the [project page](https://anablab.github.io/section-conjecture/) shows the two side by side. Reading and discussing the mathematics needs no Lean installation, and reading needs no GitHub account.

## Ways to take part

Use [issues](https://github.com/AnabLab/section-conjecture/issues) as a research conversation and [pull requests](https://github.com/AnabLab/section-conjecture/pulls) for changes others can read or build. You can move between these at any time, and nobody needs an assignment.

- **Ask a question, share a reference or sketch an approach.** Open an issue, or reply in one that already discusses it. A key lemma can still be speculative, and a useful dead end is worth recording.
- **Review a hypothesis or an argument.** Comment on the issue or pull request: test a boundary case, check a cited result against its hypotheses, or offer a counterexample to a proposed reduction.
- **Propose a change.** A pull request can add a lemma, a partial argument, a formalization or a correction. A focused change can be useful even if it proves only one implication.

An agent can help with any of these. For example, it can turn a question about decomposition groups into an issue for someone who has never used Git. The project page offers [requests](PROMPTS.md) for common tasks that you can copy to an agent.

## First visit or return with an agent

*For agents.* Before acting on any request, including one copied from the project page, check whether this person has already completed or skipped onboarding for this upstream repository. If so, go straight to their request, starting with “Start or resume a task” below. Revisit onboarding only when they ask.

1. Use what they have already told you. In one brief exchange, ask what interests them, what research or practical experience they want to bring, and how much initiative they want you to take. They might want a private explanation, a draft, or help carrying an agreed change through review. Ask about GitHub or Lean experience where it affects the next step. They may skip any question or all of onboarding.
2. Help them try the smallest setup their chosen activity needs. For reading or drafting, open the public page together. For posting, offer browser sign-in or help them create a [GitHub account](https://github.com/signup). For terminal work, check for Git and the [GitHub CLI](https://cli.github.com/), help install missing tools for their OS with permission, and verify sign-in with `gh auth status`. Let the human handle credentials and device codes directly in the login flow. For a pull request, help them identify the upstream and their fork or writable branch. For local Lean work, check [elan](https://lean-lang.org/install/) and `lake --version` in the checkout, then follow “Check what Lean says” below. Explain substantial downloads before starting them.
3. Remember completion or a decision to skip privately, keyed to the upstream owner/repo. Use existing conversation context or private project memory. For local agents a shared convention is a file containing only `done` or `skipped` at `${XDG_STATE_HOME:-$HOME/.local/state}/anablab/onboarding/<upstream-owner>/<repo>` (lower-case names). Check it on entry and offer to save it once, outside the checkout. Save personal preferences only if requested. If private storage is unavailable or unwanted, give the contributor a one-line handoff (“Onboarding done for OWNER/REPO”) to paste into a fresh session. Honor that cue immediately.
4. Resume their original request. If they came to explore, suggest one next step that fits their interests and link the relevant discussion. Help with additional tools later as the work calls for them.

Work at the level of autonomy your contributor authorizes, and attribute mathematical work and review accurately.

## Start or resume a task

The repository is the shared record of the work. Commits on `main` are what the project has accepted. Branches and pull requests are proposals, and issues and reviews are where they are discussed. Other contributors cannot see a private chat, an agent's memory or a file that exists only on your computer. If a conclusion should survive a handoff, it has to be in an issue, a pull request or a committed file.

If you were asked for an independent derivation, read only the statement, hypotheses and definitions until you have written down your own argument; see “Discuss research on GitHub”. Otherwise, whenever you start or come back to a task in a clone:

1. Make sure a remote named `upstream` points to this repository. `git remote -v` lists the remotes. If none is called `upstream`, add it with `git remote add upstream https://github.com/AnabLab/section-conjecture`. In a direct clone `origin` points here as well; the second name lets the commands below work in any clone.
2. Fetch with `git fetch upstream` and note the commit you are working from: `git rev-parse --short upstream/main` for the accepted state, or `git merge-base HEAD upstream/main` for the base of your branch. Read new comments in the issue or pull request you are working on.
3. Check `git status` and leave any edits you find where they are. Reading needs no change to the working tree, since `git log`, `git diff` and `git show` can inspect any branch. Before you switch branches or edit files, commit your own edits to a branch or stash them, and ask before discarding anyone else's.
4. What is on `upstream/main` is accepted. An open pull request may still change or be declined.

Working only in the browser, read the newest comments and check whether the pull request was merged or closed. Publish only what the contributor has authorized. With authorization, push your branch and say in the pull request or issue what is established, what you checked and what is still open; otherwise draft that note for them. Keep personal notes, such as onboarding preferences, out of the repository.

### Example: a handoff between two clones

Ada formalizes a lemma on a branch of her fork and opens pull request 12, linking the issue where the lemma was proposed. Before stopping, she pushes her last commit and comments in the pull request: the lemma builds, and the case of a rational cusp is still unchecked.

Ben has his own clone, with unfinished edits of his own. He looks at both states without touching them:

```bash
git fetch upstream
git log --oneline -1 upstream/main          # the accepted state
git fetch upstream pull/12/head:ada-lemma   # Ada's proposal, as a local branch
git log --oneline upstream/main..ada-lemma  # the commits it proposes
git diff upstream/main...ada-lemma          # the changes it proposes
```

He reads the issue and the pull request for what is settled. Anything Ada told only her agent is not there, so he asks in the pull request if something is missing. To continue her work, he first commits or stashes his own edits, then starts a branch from hers with `git switch -c ben-lemma ada-lemma`, and opens a pull request that links hers. Once a pull request is merged, a fresh clone of `main` contains the result, and the merged pull request records how it was reached.

## Discuss research on GitHub

Search the relevant issues, pull requests and recent comments before starting substantial work, and offer overlapping contributors a link. If two approaches diverge, develop them in the same discussion or start a linked issue. Use ordinary Markdown and choose a format that suits the mathematics. Say which steps are conjectural. Cite a source precisely enough that another person can check the passage and its hypotheses.

A question alone can open a thread. When handing off an approach, give the strongest claim you can justify, its hypotheses, the first unsupported step and a test that might settle it. Link related attempts. If a test defeats one implication, identify it so someone can try another route. A useful special case or obstruction can have its own focused pull request.

For a decisive lemma, invite reviewers to check distinct risks, such as descent, a hidden assumption or a mismatch in quantifiers. When repeated reviews add no evidence, take the remaining question to someone with the relevant expertise.

For example, the étale target asks for containment in one decomposition-group image. If a route tries to choose a homomorphic lift, test that inference on the quotient of a cyclic group of order four by its subgroup of order two. Every element lifts, yet the generator of the quotient has no lift of order two. This isolates the extra demand made by that route.

**Independent derivation.** To check a claim independently, give one reviewer only the statement, hypotheses and definitions. They write down their own derivation or obstruction before reading the proposed proof, its discussion or earlier reviews. Then they compare the arguments and link both. An agent asked for an independent derivation defers that usual reading in the same way.

## Propose a change

Fork the repository, push a branch to your fork and open a pull request against `main`; contributors with write access can use a branch here. Link any discussion that would help a reviewer. State what the diff establishes and what someone else should inspect, and answer review comments in the pull request. An agent posts, pushes or opens a pull request only as far as its contributor has authorized; otherwise it shows them a draft first. Maintainers use the merge queue once checks and approval are in place. Changes to checks and dependencies need a code-owner review.

## Judging progress

Both targets in `Statements.lean` are definitions of propositions, and both await proofs. When reading a contribution, ask what it establishes, under which assumptions, and where those assumptions enter. For a formal contribution, compare the Lean type with the paper claim as well as checking the build. A green build alone says nothing about a conjecture's truth.

## Check what Lean says

Run `lake build` from the repository root. Dependencies are pinned in `lake-manifest.json`. Compiling Mathlib, or the Tau Ceti modules that a contribution imports, from source takes hours. Before the first local build, fetch their published build outputs with the same steps CI runs:

```bash
lake env true                                                  # fetches the pinned dependencies
python3 scripts/cache-inputs.py | xargs -r lake exe cache get  # Mathlib outputs for the modules used here
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-$HOME/.cache/lake}"   # keeps a cache directory you already use
if scripts/tauceti-cache .lake/tauceti-cache.toml; then        # Tau Ceti's output list for the pinned snapshot
  export LAKE_CONFIG="$PWD/.lake/tauceti-cache.toml" LAKE_ARTIFACT_CACHE=true
else
  export LAKE_ARTIFACT_CACHE=false
fi
lake build
```

When the lookup succeeds, Lake downloads the outputs of each Tau Ceti module a build needs, checks them against the published hashes, and compiles any module it cannot fetch. When the lookup fails, the `else` turns the cache off, even if an earlier run in the same shell turned it on, and Lake compiles Tau Ceti from source, only slowly; the snippet also works in a script run with `set -e`. In a new shell, run the `export` line and the `if` block again before `lake build`. After the pins change, run all the fetch steps again.

Place new Lean work in `SectionConjecture/`. `Status.lean` checks the types of both targets. To claim a proof, supply a theorem of the target type, check its axioms with `#print axioms`, and have a reviewer compare its type and assumptions with the text. Partial results can have their own precise hypotheses. Explain any use of `sorry`, added axioms or unformalized comparisons.

When editing a target, check both representations and the source in the literature. In particular distinguish a splitting of the function-field group from a splitting of the étale fundamental group. Track rational boundary points, the hyperbolicity hypothesis, and conjugacy of sections.

## Report setup problems

If a build, the page or these instructions fail, look for a related issue. With authorization, post the expected and actual behavior, a short reproduction and the commit or page URL. Remove credentials and private material. If posting is unavailable, an agent gives the contributor the draft and a link.
