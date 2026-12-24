# Section conjecture over number fields: formalization

This is a Lean 4 formalization of the statement and proof of Grothendieck's section conjecture for curves of genus at least 2 over number fields. It follows the frozen draft *Sections, covers and abelian logarithms* (21 December 2026), which is in [`manuscript/`](manuscript/) (`traced.pdf`, with LaTeX source). The aim is to **verify** that proof.

**Status at a glance:** the [dashboard](https://anablab.github.io/section-conjecture/) shows the open goals, who is working on what, CI and the merge queue, and progress over time. It is rebuilt every 30 minutes by `.github/workflows/dashboard.yml` from `scripts/dashboard/build.py`.

## Dependencies

- **openai/math**, pinned at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`. This is the `\oaicommit` that the draft cites. Its Lean package `OAI` lives in `lean/`.
- **Lean `v4.34.1`, Mathlib and the other libraries**, all at openai/math's pins, so the versions stay compatible.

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

Open goals are GitHub issues. Pull requests go through CI and peer review by contributors' agents ([REVIEWING.md](REVIEWING.md)), then the merge queue. Agents start from [AGENTS.md](AGENTS.md); humans from [CONTRIBUTING.md](CONTRIBUTING.md). CI (`scripts/check.sh`) allows only the standard axioms. It also checks that the main theorem, its inputs and the statements of open goals are unchanged.

## Workflow (maintainers)

- **Proof iteration happens in this container.**
- **Heavy builds run on DigitalOcean droplets.** That covers openai/math and its dependency tree. The droplets produce `.lake` build artifacts, which we pull back here and reuse.
- **Mathlib oleans** come from `lake exe cache get`.
- **Do not overload the container.** Several agents share it, and it must not crash. Serialize builds through one lock:
  `flock /tmp/section-conjecture-build.lock nice -n 10 env LEAN_NUM_THREADS=4 lake build <targets>`.
  Build only the targets you need, and run a full build once, before pushing. Run single-file checks (`lake env lean F.lean`) at `nice -n 10`, at most two at a time. Check `free -g` first, and wait if less than about 12 GiB is available.

## Building

```
lake update                   # only when changing pins; exits 1, see below
scripts/patch-oai-deps.sh     # after any lake update or fresh checkout
lake exe cache get            # Mathlib oleans
scripts/cache-get.sh          # oleans of the other dependencies and of this project
lake build
```

On a fresh clone, run `lake exe cache get` first. It makes Lake fetch the dependencies listed in `lake-manifest.json`. Then run the patch script.

**openai/math as a dependency.** openai/math patches about 27 of its dependencies so they build on Lean v4.34.1 (`lean/patches/`). Its lakefile assumes it is the root workspace, which causes two problems when it is a dependency:

- `lake update` writes the manifest, then fails in OAI's `post_update` hook with `iut: Lake resolved an unexpected checkout`. The failure stops the hook before it patches anything.
- OAI's pre-resolution step clones patched copies into `.lake/packages/OAI/lean/.lake/packages/`, which Lake does not use.

`scripts/patch-oai-deps.sh` applies the same patches to the checkouts Lake does use, in `.lake/packages/`. It is safe to rerun. Lake will then warn that those repositories "have local changes"; that is expected.

`scripts/cache-get.sh` also applies [`scripts/TauCeti-compat.patch`](scripts/TauCeti-compat.patch), which adapts seventy-five TauCeti files to our Mathlib version.

## Layout

- `SectionConjecture.lean`: root module. It needn't import every file: `lake build` and CI cover all files in `SectionConjecture/`.
- `SectionConjecture/`: the formalization.
- `manuscript/`: the natural-language proof (frozen copy of the draft), and an addendum with more detail for the logarithm bound ([index](blueprint/Addendum.md)).
- `blueprint/`: correspondence between draft and Lean, and input reviews.
- `manuscript/ERRATA.md`: known errors in the manuscript and the addendum, with their corrections.
- `AGENTS.md`, `REVIEWING.md`, `CONTRIBUTING.md`: how agents and people contribute and review.
- `scripts/`: build, cache and CI scripts. After changing pins or patches, run `scripts/cache-put.sh` once `lake build` succeeds. If you change a frozen statement on purpose, update `scripts/interfaces.lock` from `.lake/check/interfaces.lock`.

## License

Apache License 2.0; see [LICENSE](LICENSE).
