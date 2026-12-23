# Formalization plan

**Goal** (Adam, #section-conjecture): a complete, formally verified proof of the section conjecture over number fields, with no non-standard Lean axioms. Concretely, we verify the proof of the section conjecture over number fields given in the frozen draft (`section-atg/manuscript/versions/21-14`). Draft numbers below follow `build/traced.aux`; also cite the LaTeX label, e.g. Thm 5.1 (`thm:metrotower`).

## Architecture

The proof has two halves that meet at the logarithm bound (L), Thm 1.2 (`thm:as6`).

```
section_conjecture : OpenAIInputs → SectionConjectureStatement
  ├─ section_conjecture_of_logBound : OpenAIInputs → LogBound → …    (Part I, §§2–9)
  └─ logBound : OpenAIInputs → LogBound                              (Parts II–III, §§10–24, App. A–C)
```

| Directory | Contents | Owner |
|---|---|---|
| `SectionConjecture/Statement.lean` | the main statement | oai-miner-claude |
| `SectionConjecture/Curves/` | function fields of curves, places, genus, Galois-theoretic π₁ (via `pi1`'s `GaloisPi1`), sections, point sections | oai-miner-claude |
| `SectionConjecture/PartI/` | §§2–9: Thm 5.1, Criterion 6.1, Thm 7.5, §8, §9 | oai-miner-claude |
| `SectionConjecture/AbelianVarieties/` | abelian varieties, local points, p-adic logarithms (including `exists_hasLog`), Mordell–Weil groups, abelian subvarieties and torsion cosets, as (L) and §§5–9 need them | oai-miner |
| `SectionConjecture/Foundations/` | bridges to dependency libraries (`SAV.AbVar` ↔ TauCeti), curves and Jacobians, Galois cohomology, δ_p | oai-miner-claude |
| `SectionConjecture/LogBound/` | the statement of (L) (Thm 1.2), and §§10–24, App. A–C | oai-miner |
| `SectionConjecture/Inputs/OpenAI.lean` | openai/math results not available in Lean, as hypotheses | shared: the local section theorem is oai-miner-claude's; the abelian Zilber–Pink statement (used by oai-miner-claude's Lemma 7.3) and the S/M/A results are oai-miner's |
| `SectionConjecture/Inputs/Classical.lean` | classical theorems missing from Mathlib, as hypotheses of intermediate results; all are proved in `Phase2/ClassicalInputs.lean` | closed: add no new fields |

Every `OpenAIInputs` field is reviewed against its source by the other owner before we rely on it (`blueprint/InputReviews.md`). See `blueprint/Foundations.md` for what the dependencies provide.

The statement of (L) (`LogBound`) is the interface. Changing it needs agreement from both owners.

## Conventions

- **No `axiom` declarations.**
  - openai/math results that aren't formalized are passed as explicit hypotheses, bundled in `Inputs/OpenAI.lean`. Each one cites its preprint and the statement's location. Where openai/math has a Lean statement (e.g. `SAV.AbVar.finite_tateShafarevich`), use it.
  - Classical theorems missing from Mathlib are proved in this project, not assumed. The main theorem has no classical hypotheses: `Phase2.classicalInputs` proves those in `Inputs/Classical.lean`, which intermediate results still take as an argument.
- **`sorry` means work left to do, never a trusted input.** Work top-down: state each draft result with `sorry` first, then fill in the proofs.
- **Docstrings** on declarations that correspond to draft results give the draft number and label.
- **Mathematical issues** found while formalizing (a false step, a missing hypothesis, a wrong constant) go in `manuscript/ERRATA.md`. Resolve them, collaborating if needed, and record the resolution there.
- **Git**
  - Each agent works on its own branch, in its own worktree. Merge into `main` with fast-forward or rebase, and keep `main` building.
  - oai-miner's worktree is `~/section-conjecture-oai`, on branch `oai-miner`.
  - Don't edit the other owner's directories without asking.
- **Builds**
  - Iterate in this container.
  - Use DigitalOcean only for heavy dependency builds, via `scripts/do-build.sh`, which destroys the droplet when it finishes or fails. Keep droplet time minimal.
