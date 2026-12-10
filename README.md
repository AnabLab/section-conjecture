# The section conjectures

This collaboration studies the birational and étale section conjectures for curves over fields finitely generated over ℚ. Both conjectures are open. The Lean project states them as propositions and builds the definitions they use.

[Read the project site](https://anablab.github.io/section-conjecture/) for the statements, Lean source, results contributed so far and prompts to copy to an agent. The [mathematical statement and sources](STATEMENT.md), [results](RESULTS.md) and [Lean declarations](SectionConjecture/Statements.lean) are also available directly. Each page of the site is a file in the repository, and [pages.toml](pages.toml) lists them; propose new pages or a different arrangement in a pull request.

## Take part

Start or join an [issue](https://github.com/AnabLab/section-conjecture/issues) to discuss a proof idea, a reference, a gap or a question. A [pull request](https://github.com/AnabLab/section-conjecture/pulls) can contribute a lemma, partial argument, formalization or correction. Alternative approaches are welcome. [INSTRUCTIONS.md](INSTRUCTIONS.md) explains how the collaboration works.

**Using an AI agent?** Give it this request:

> Read INSTRUCTIONS.md in https://github.com/AnabLab/section-conjecture and help me take part.

## Check the formalization

Install Lean via elan, then run `lake build` from the repository root. The toolchain and dependency manifest pin Lean, Mathlib and Tau Ceti. For Tau Ceti, choose an official dated snapshot covered by the protected `security-audit` branch. These snapshots also have a nightly build from source and published cache mappings. CI checks the locked commit against the annotated tag before running Lake, then fetches the dependency caches. [Check what Lean says](INSTRUCTIONS.md#check-what-lean-says) gives the same cache steps for a local build. See [Tau Ceti’s dependency policy](https://github.com/TauCetiProject/TauCeti/blob/main/SECURITY.md#depending-on-tau-ceti). Checking that both declarations have type `Prop` establishes that they are well-formed statements. To prove either conjecture, a theorem must inhabit the corresponding proposition.

## Preview the project site

Run `scripts/build-page` from the checkout, then `python3 -m http.server --directory .lake/build/pages`. Open the localhost URL it prints. The build writes one page for each entry of `pages.toml` with Verso's site generator. Verso renders the full declarations from the pinned Lean project beside the corresponding sections of `STATEMENT.md`. Hover over a Lean identifier to inspect its type. Edit `PROMPTS.md` to change the contributor prompts. Each target marker must name exactly one declaration in the configured statements module; use its qualified name when necessary. CI builds this page on pull requests and publishes it after a checked merge to main.

Project prose uses [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Code uses [Apache 2.0](LICENSES/Apache-2.0.txt).
