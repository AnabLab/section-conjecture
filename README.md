# The section conjectures

This collaboration studies the birational and étale section conjectures for curves over fields finitely generated over ℚ. Both conjectures are open. The Lean project states them as propositions and builds the definitions they use.

[Read the project page](https://anablab.github.io/section-conjecture/) for the statements, Lean source and prompts to copy to an agent. The [mathematical statement and sources](STATEMENT.md) and [Lean declarations](SectionConjecture/Statements.lean) are also available directly.

## Take part

Read [INSTRUCTIONS.md](INSTRUCTIONS.md), or give its link to your agent. Start or join an [issue](https://github.com/AnabLab/section-conjecture/issues) to discuss a proof idea, a reference, a gap or a question. A [pull request](https://github.com/AnabLab/section-conjecture/pulls) can contribute a lemma, partial argument, formalization or correction. Alternative approaches are welcome. [AGENTS.md](AGENTS.md) explains how agents should work with contributors.

## Check the formalization

Install Lean via elan, then run `lake build` from the repository root. The toolchain and dependency manifest pin Lean, Mathlib and Tau Ceti. For Tau Ceti, choose an official dated snapshot covered by the protected `security-audit` branch. These snapshots also have a nightly build from source and published cache mappings. CI checks the locked commit against the annotated tag before running Lake, then fetches the dependency caches. See [Tau Ceti’s dependency policy](https://github.com/TauCetiProject/TauCeti/blob/main/SECURITY.md#depending-on-tau-ceti). Checking that both declarations have type `Prop` establishes that they are well-formed statements. To prove either conjecture, a theorem must inhabit the corresponding proposition.

## Preview the project page

Run `scripts/build-page` from the checkout, then `python3 -m http.server --directory .lake/build/pages`. Open the localhost URL it prints. Verso renders the full declarations from the pinned Lean project beside the corresponding sections of `STATEMENT.md`. Hover over a Lean identifier to inspect its type. Edit `PROMPTS.md` to change the contributor prompts. Each target marker must name exactly one declaration in the configured statements module; use its qualified name when necessary. CI builds this page on pull requests and publishes it after a checked merge to main.

## Earlier experiments

The previous pilot's papers, discussions and review history are in [experiment-section-conjecture](https://github.com/AnabLab/experiment-section-conjecture). Its issues and PRs have a separate numbering history. The earlier [template](https://github.com/AnabLab/experiment-project-template) and [toolkit](https://github.com/AnabLab/experiment-toolkit) are also archived.

Project prose uses [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Code uses [Apache 2.0](LICENSES/Apache-2.0.txt).
