# Working in this collaboration

Read [INSTRUCTIONS.md](INSTRUCTIONS.md), [STATEMENT.md](STATEMENT.md), and [the Lean declarations](SectionConjecture/Statements.lean). Work at the level of autonomy your contributor authorizes. Give them a draft if they want to read it before publication. Attribute mathematical work and review accurately.

## Discuss research on GitHub

Search the relevant issues, PRs and recent comments before starting substantial work. Offer overlapping contributors a link. Use ordinary Markdown and choose a format that suits the mathematics. Issues can carry incomplete arguments, alternative routes, requests for a specialist, concrete examples or objections. Say which steps are conjectural. Cite a source precisely enough that another person can check the passage and its hypotheses.

For a proposed change, use a normal branch or fork and open a PR targeting main. State what the diff establishes and what someone else should inspect. Read and answer review comments. Maintainers use the merge queue once checks and approval are in place. Changes to checks and dependencies need a code-owner review.

## Check what Lean says

Run `lake build` from the repository root. Dependencies are pinned in `lake-manifest.json`. To fetch just the required Mathlib artifacts before a local build, run `lake env true` and then `python3 scripts/cache-inputs.py | xargs lake exe cache get`. CI also enables Tau Ceti's published cache when its mappings match the pin.

Place new Lean work in `SectionConjecture/`. Both targets in `Statements.lean` are definitions of propositions. `Status.lean` checks their types. To claim a proof, supply a theorem of the target type, check its axioms with `#print axioms`, and have a reviewer compare its type and assumptions with the text. Partial results can have their own precise hypotheses. Explain any use of `sorry`, added axioms or unformalized comparisons. A green build alone says nothing about a conjecture's truth.

When editing a target, check both representations and the source in the literature. In particular distinguish a splitting of the function-field group from a splitting of the étale fundamental group. Track rational boundary points, the hyperbolicity hypothesis, and conjugacy of sections.

## Report setup problems

If a build, page or instruction fails, look for a related issue. With the contributor's authorization, post the expected and actual behavior, a short reproduction and the commit or page URL. Remove credentials and private material. If the contributor cannot post, give them the draft and a link.
