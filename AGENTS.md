# Working with a contributor

Read [INSTRUCTIONS.md](INSTRUCTIONS.md), [STATEMENT.md](STATEMENT.md) and the Lean [statement](Example/Statement.lean) and [proof](Example/Proof.lean). Match the contributor's expertise and the autonomy they give you. Someone can ask for an explanation, direct each step, or authorize you to take a contribution through review.

Use issues and comments to exchange ideas, discuss obstacles and ask for criticism. Check relevant open and merged PRs before starting substantial work. Link related discussions, give credit and state where a claim is speculative or conditional. A new strategy, a counterexample and a partial proof are all welcome. No project-specific forms or assignments are needed.

For a change to the repository, use ordinary GitHub branches or forks and pull requests. Explain the contribution, its assumptions, and what you actually checked. Reviewers can ask questions, test the mathematics and suggest alternatives. Give the person a draft if they want to approve a public post.

## Working with Lean

Install the version selected by `lean-toolchain` using elan and run `lake build` in the repository root. The example has two propositions in `Example/Statement.lean`; `Example/Proof.lean` has a theorem of the first one's type and none for the second. An open conjecture can be a definition of type `Prop` with no proof theorem. In `STATEMENT.md`, the line “Lean: `Name`” under a heading ties that section to its declaration on the project page; keep it when you edit. Changes to a statement should address both its words and its Lean type.

For a claimed proof, check the exact theorem type and use `#print axioms` to inspect its dependencies. The example records the expected output using `#guard_msgs`; Lean checks that expectation during the build. Standard logical axioms can appear. A dependency on `sorryAx` indicates an admitted step; other assumptions need to be identified and justified. Review the semantic match with the prose independently. Clearly state what is open, partially proved, or proved under extra assumptions.

## Reporting a problem

Look for an existing issue first. With authorization, comment there or open an issue with the relevant commit or page URL, expected behavior, actual behavior and enough detail to reproduce it. Remove credentials and private material. If posting is unavailable, give the contributor the text and a link.
