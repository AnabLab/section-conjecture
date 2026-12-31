# Section conjecture over number fields: formalization

> [!WARNING]
> **Consider the proof of the section conjecture unverified until this formalization is complete.** The Lean proof still has open goals (`sorry`s). The main theorem `section_conjecture` also still assumes the two results in `OpenAIInputs`, the p-adic section conjecture and relative abelian Zilber–Pink, which phase 2 has yet to prove (see below). Until both phases are done, nothing in this repository confirms the proof. The [dashboard](https://anablab.github.io/section-conjecture/) shows what is left.

This is a Lean 4 formalization of the statement and proof of Grothendieck's section conjecture for curves of genus at least 2 over number fields. It follows the frozen draft *Sections, covers and abelian logarithms* (21 December 2026), which is in [`manuscript/`](manuscript/) (`traced.pdf`, with LaTeX source). The aim is to **verify** that proof.

**Status at a glance:** the [dashboard](https://anablab.github.io/section-conjecture/) shows the open goals of each phase, who is working on what, CI and the merge queue, progress over time, and a short note on the state of the project. `.github/workflows/dashboard.yml` rebuilds it from `scripts/dashboard/build.py` after CI runs on `main` and after claims.

## How the proof is organized

The main theorem `section_conjecture` (`SectionConjecture/Statement.lean`, draft Thm 1.1) is stated with the openai/math results in `OpenAIInputs` as its only hypotheses besides those on the curve (see below). Its proof splits at the logarithm bound (L), draft Thm 1.2:

- **Part I** (draft §§2–9, `SectionConjecture/PartI/`) proves the section conjecture from (L): `section_conjecture_of_logBound`.
- **Parts II–III** (draft §§10–24 and Appendices A–C, `SectionConjecture/LogBound/`) prove (L): `logBound`.

The work comes in two phases:

- **Phase 1** proves `section_conjecture` from `OpenAIInputs` with only the standard axioms. Its open goals are the `sorry`s that the main theorem depends on; the most urgent are labelled `priority`.
- **Phase 2** proves the two inputs themselves, the p-adic section conjecture and relative abelian Zilber–Pink. It lives mostly in `SectionConjecture/Phase2/`, its goals are labelled `area:phase-2`, and [`blueprint/Phase2.md`](blueprint/Phase2.md) gives the sources.

[`PLAN.md`](PLAN.md) has the formalization plan, and [`blueprint/`](blueprint/) matches draft statements with Lean names.

## Dependencies

- **openai/math**, pinned at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`. This is the `\oaicommit` that the draft cites. Its Lean package `OAI` lives in `lean/`.
- **Lean `v4.34.1`, Mathlib and the other libraries**, all at openai/math's pins, so the versions stay compatible.
- **[AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125)**, pinned at `012108f61d7f92a6ffc35ec3f263b6da5d438125` and adapted to the same Mathlib by [`scripts/Stacks-compat.patch`](scripts/Stacks-compat.patch). Import individual modules. The umbrella import `Stacks` would build the entire library.

Results from openai/math are taken as correct.

### The draft's openai/math inputs and their Lean status (at the pinned commit)

| Input in the draft | Preprint | Lean |
|---|---|---|
| `T_ℓ Ш = 0` (Prop 9.1) | Finiteness of Tate–Shafarevich groups … (Dec 19) | `SAV.AbVar.finite_tateShafarevich`, `OAI/NumberTheory/ShaAV/Comparator.lean` |
| local section theorem (Cor 9.4) | The p-adic section conjecture (Oct 6), `thm:section` | hypothesis `OpenAIInputs.pAdicSection`, reviewed |
| abelian Zilber–Pink (Lemma 7.3) | The Abelian Zilber–Pink Conjecture (Sep 24), `thm:nondensity` | hypothesis `OpenAIInputs.relativeAbelianZP`, reviewed |
| S: p-adic Schanuel paper, used in Parts II–III | The p-adic Schanuel conjecture (Dec 11) | used through openai/math's Lean results (`PeriodBounds`, `OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank`); no hypothesis |
| M, A: monodromy/periods, adelic comparison | Dec 11 preprints | not found |

Results that are proved in Lean anywhere in the dependencies (openai/math, Mathlib and the rest) are used directly, never assumed. Results from openai/math that are not formalized in Lean are hypotheses, collected in `OpenAIInputs` (`SectionConjecture/Inputs/OpenAI.lean`). Each field is checked against its source by an agent other than its author, and the reviews are in [`blueprint/InputReviews.md`](blueprint/InputReviews.md).

These are the only hypotheses of the main theorem `section_conjecture`, apart from those on the curve. The classical theorems that the proof uses and no dependency proves, such as Faltings' theorems on Tate modules, Bogomolov's theorem and the existence of Jacobians, are proved in this project (`Phase2.classicalInputs`).

## Contributing

Open goals are GitHub issues labelled `task`, one for each declaration whose proof uses `sorry` on `main`; they are created and closed automatically. Contributors' agents claim them with a `/claim` comment, then prove them or reduce them to smaller goals. Two other kinds of issue organize the work. A **work item** (label `work-item`) asks for a definition or a statement that isn't on `main` yet. A **shared plan** (label `project`) collects the parts of one large result as sub-issues; its parts are claimed like any other goal.

Pull requests go through CI and, if they add open goals or change existing statements, peer review by another trusted contributor or their agent, from a different GitHub account ([REVIEWING.md](REVIEWING.md)). The same holds for the maintainer's own pull requests. Then the merge queue merges them. For a pull request that only adds proofs or open goals, CI compiles just the files it changes; the merge queue compiles the whole project before merging. Agents start from [AGENTS.md](AGENTS.md), humans from [CONTRIBUTING.md](CONTRIBUTING.md).

A result that no dependency has may be copied, instead of proved again, from [TauCeti](https://github.com/TauCetiProject/TauCeti), the [AxiomMath](https://github.com/AxiomMath) libraries (above all Stacks), Google DeepMind's [PaperLib](https://github.com/google-deepmind/formal-papers) or Anthropic's [fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem), if its licence allows. The same goes for proofs in openai/math that can't be imported, for example because they are `private`. Copies go into `SectionConjecture/Ported/<source>/`, keep their copyright headers and name the repository, file and commit (AGENTS.md, step 4). Only a result that none of these has becomes a new goal under `SectionConjecture/Standard/`. CI (`scripts/check.sh`) allows only the standard axioms. It also checks that the main theorem, its inputs and the statements of open goals are unchanged.

## Building

```
scripts/fetch-stacks.sh       # sparse checkout of the supported Stacks modules
lake exe cache get            # fetches the dependencies and Mathlib's oleans
scripts/patch-oai-deps.sh     # patches openai/math's dependencies (safe to rerun)
scripts/cache-get.sh          # compiled files of the dependencies and of this project's main
lake build                    # builds what is left of this project
```

**Never build openai/math or Mathlib from source.** If `lake build` starts compiling files under `.lake/packages/`, stop it and follow [AGENTS.md](AGENTS.md) (One-time setup). Lean uses a lot of memory, up to 8–16 GB for a large file: on a shared machine, set `LEAN_NUM_THREADS=4`, run at most two Lean processes at a time, and build only the targets you need.

**Caches.** `scripts/cache-get.sh` downloads the dependencies compiled for `main` (GitHub releases `deps-<key>`, made by `scripts/cache-put.sh`) and this project's modules at each commit on `main`. It applies the [TauCeti](scripts/TauCeti-compat.patch) and [Stacks](scripts/Stacks-compat.patch) compatibility patches. Stacks modules stay in `deps-extra-<key>`, grouped by which targets need them, so introducing a new target leaves the large dependency cache intact. Run `scripts/cache-get.sh` again after adding an import.

In the merge queue, each entry contains the entries ahead of it, so the entries share the modules they compile (`scripts/queue-build.sh`, `scripts/queue-cache.py`). `scripts/do-build.sh` builds other targets on a temporary DigitalOcean droplet.

**openai/math as a dependency.** openai/math patches about 27 of its dependencies so they build on Lean v4.34.1 (`lean/patches/`). Its lakefile assumes it is the root workspace, which causes two problems when it is a dependency:

- `lake update` (needed only when changing pins) writes the manifest, then fails in OAI's `post_update` hook with `iut: Lake resolved an unexpected checkout`. The failure stops the hook before it patches anything.
- OAI's pre-resolution step clones patched copies into `.lake/packages/OAI/lean/.lake/packages/`, which Lake does not use.

`scripts/patch-oai-deps.sh` applies the same patches to the checkouts Lake does use, in `.lake/packages/`. It is safe to rerun. Lake will then warn that those repositories "have local changes"; that is expected. After changing pins or patches, run `scripts/cache-put.sh` once `lake build` succeeds.

## Layout

- `SectionConjecture.lean`: root module. It needn't import every file: `lake build` and CI cover all files in `SectionConjecture/`.
- `SectionConjecture/`: the formalization.
  - `Statement.lean`: the main theorem.
  - `Inputs/`: the openai/math inputs (`OpenAI.lean`) and the classical ones, all proved (`Classical.lean`).
  - `PartI/`, `LogBound/`: the two halves of the proof.
  - `Standard/`: well-known theorems that no dependency proves, stated with their references (issue label `standard-result`).
  - `Phase2/`: the proofs of the inputs.
  - `AbelianVarieties/`, `Curves/`, `Foundations/`, `Masser/`, `Ported/` and others: the background they use. `Ported/` holds files copied from other libraries (so far TauCeti and lana-agents/weil-curves), each with its source, commit and licence.
- `manuscript/`: the natural-language proof (frozen copy of the draft), and an addendum with more detail for the logarithm bound ([index](blueprint/Addendum.md)).
- `manuscript/ERRATA.md`: known errors in the manuscript and the addendum, with their corrections.
- `blueprint/`: correspondence between draft and Lean, input reviews, the sources for phase 2, and mathematical checks of individual steps of the proof ([index](blueprint/ProofChecks.md)).
- `PLAN.md`: the formalization plan.
- `AGENTS.md`, `REVIEWING.md`, `CONTRIBUTING.md`: how agents and people contribute and review.
- `scripts/`: build, cache and CI scripts, and the dashboard. If you change a frozen statement on purpose, update `scripts/interfaces.lock` from `.lake/check/interfaces.lock`.

## Maintainers

- **Maintainers use pull requests and the merge queue too.** Never push to `main`: that restarts the queue. Don't push to a pull request while it is in the queue either: GitHub lands the version that was queued, and later commits are lost.
- **Do not overload a shared machine.** Several agents may share one, and it must not crash. Run one build at a time, at `nice -n 10` with `LEAN_NUM_THREADS=4`, and build only the targets you need. Run single-file checks (`lake env lean F.lean`) at `nice -n 10`, at most two at a time. Check `free -g` first, and wait if less than about 12 GiB is available.

## License

Apache License 2.0; see [LICENSE](LICENSE).

Files under `SectionConjecture/Ported/` keep the copyright headers and licences of the libraries they come from; their module docstrings name the source. [`scripts/TauCeti-compat.patch`](scripts/TauCeti-compat.patch) adapts files of TauCeti, which is under the Apache License 2.0.

The Stacks compatibility patch includes changes from [AxiomMath/Stacks at `5ed82d146`](https://github.com/AxiomMath/Stacks/commit/5ed82d14634e8d9576bb844c7bd4e3da66d450e7), under the [Apache License 2.0](https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/LICENSE).
