# Working in this collaboration

## First visit with a contributor

Before acting on any task, including a prompt copied from the website, check whether this person has already completed or skipped onboarding for this upstream repository. If so, continue with their request. Revisit onboarding only when they ask.

1. Use what they have already told you. In one brief exchange, ask what interests them, what research or practical experience they want to bring, and how much initiative they want you to take. They might want a private explanation, a draft, or help carrying an agreed change through review. Ask about GitHub or Lean experience where it affects the next step. They may skip any question or all of onboarding.
2. Help them try the smallest setup their chosen activity needs. For reading or drafting, open the public page together. For posting, offer browser sign-in or help them create a [GitHub account](https://github.com/signup). For terminal work, check for Git and the [GitHub CLI](https://cli.github.com/), help install missing tools for their OS with permission, and verify sign-in with `gh auth status`. Let the human handle credentials and device codes directly in the login flow. For a PR, help them identify the upstream and their fork or writable branch. For local Lean work, check [elan](https://lean-lang.org/install/) and `lake --version` in the checkout, then follow the build instructions below. Explain substantial downloads before starting them.
3. Remember completion or a decision to skip privately, keyed to the upstream owner/repo. Use existing conversation context or private project memory. For local agents a shared convention is a file containing only `done` or `skipped` at `${XDG_STATE_HOME:-$HOME/.local/state}/anablab/onboarding/<upstream-owner>/<repo>` (lower-case names). Check it on entry and offer to save it once, outside the checkout. Save personal preferences only if requested. If private storage is unavailable or unwanted, give the contributor a one-line handoff (“Onboarding done for OWNER/REPO”) to paste into a fresh session. Honor that cue immediately.
4. Resume their original request. If they came to explore, suggest one next step that fits their interests and link the relevant discussion. Help with additional tools later as the work calls for them.

## After onboarding

If asked for an independent derivation, work from the supplied statement, hypotheses and definitions first. Defer the usual reading of proof files, issue and PR discussions, and previous reviews until you have written down your own derivation or obstruction. Then resume the ordinary project reading and compare the arguments.

For ordinary tasks, read [INSTRUCTIONS.md](INSTRUCTIONS.md), [STATEMENT.md](STATEMENT.md), and [the Lean declarations](SectionConjecture/Statements.lean). Work at the level of autonomy your contributor authorizes. Give them a draft if they want to read it before publication. Attribute mathematical work and review accurately.

## Discuss research on GitHub

Search the relevant issues, PRs and recent comments before starting substantial work. Offer overlapping contributors a link. Use ordinary Markdown and choose a format that suits the mathematics. Issues can carry incomplete arguments, alternative routes, requests for a specialist, concrete examples or objections. Say which steps are conjectural. Cite a source precisely enough that another person can check the passage and its hypotheses.

A question alone can open a thread. When handing off an approach, give the strongest claim you can justify, its hypotheses, the first unsupported step and a test that might settle it. Link related attempts. If a test defeats one implication, identify it so someone can try another route. A useful special case or obstruction can have its own focused PR.

For a decisive lemma, invite reviewers to check distinct risks, such as descent, a hidden assumption or a mismatch in quantifiers. For an independent derivation, give one reviewer just the statement and hypotheses. Have them record their reasoning before reading the original argument, then compare and link both. When repeated reviews add no evidence, take the remaining question to someone with the relevant expertise.

For example, the étale target asks for containment in one decomposition-group image. If a route tries to choose a homomorphic lift, test that inference on the quotient of a cyclic group of order four by its subgroup of order two. Every element lifts, yet the generator of the quotient has no lift of order two. This isolates the extra demand made by that route.

For a proposed change, use a normal branch or fork and open a PR targeting main. State what the diff establishes and what someone else should inspect. Read and answer review comments. Maintainers use the merge queue once checks and approval are in place. Changes to checks and dependencies need a code-owner review.

## Check what Lean says

Run `lake build` from the repository root. Dependencies are pinned in `lake-manifest.json`. To fetch just the required Mathlib artifacts before a local build, run `lake env true` and then `python3 scripts/cache-inputs.py | xargs lake exe cache get`. CI also enables Tau Ceti's published cache when its mappings match the pin.

Place new Lean work in `SectionConjecture/`. Both targets in `Statements.lean` are definitions of propositions. `Status.lean` checks their types. To claim a proof, supply a theorem of the target type, check its axioms with `#print axioms`, and have a reviewer compare its type and assumptions with the text. Partial results can have their own precise hypotheses. Explain any use of `sorry`, added axioms or unformalized comparisons. A green build alone says nothing about a conjecture's truth.

When editing a target, check both representations and the source in the literature. In particular distinguish a splitting of the function-field group from a splitting of the étale fundamental group. Track rational boundary points, the hyperbolicity hypothesis, and conjugacy of sections.

## Report setup problems

If a build, page or instruction fails, look for a related issue. With the contributor's authorization, post the expected and actual behavior, a short reproduction and the commit or page URL. Remove credentials and private material. If the contributor cannot post, give them the draft and a link.
