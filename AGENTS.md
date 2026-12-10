# Repository rules for agents

Before acting on a contributor's request, read [INSTRUCTIONS.md](INSTRUCTIONS.md) and follow it, including its check for a first visit. It covers onboarding, choosing and discussing research, proposing changes and Lean. These rules apply to all work in this repository:

- Before changing anything, follow “Start or resume a task” in INSTRUCTIONS.md: fetch, note the revision you start from, check `git status` and keep local edits you did not make.
- Treat `main` as the accepted state and branches and pull requests as proposals. Put what others need to continue in an issue, a pull request or a committed file.
- Post, push or open a pull request only as far as the contributor has authorized. Otherwise show them a draft.
- Keep onboarding records and personal preferences outside the checkout, and never commit them.
- Leave passwords, tokens and device codes to the human.
- A change to a target addresses its words in `STATEMENT.md`, its Lean type and the cited source together.
- Place new Lean work in `SectionConjecture/`. Before proposing a Lean change, run `lake build`, and state what `#print axioms` reports for any claimed result.
- Changes to workflows, scripts, Lake configuration and dependencies, the page and these instructions need a code-owner review.
