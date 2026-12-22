# Section conjecture over number fields: formalization

This is a Lean 4 formalization of the statement and proof of Grothendieck's section conjecture for curves of genus at least 2 over number fields. It follows the frozen draft *Sections, covers and abelian logarithms* (21 December 2026, `section-atg/manuscript/versions/21-14`). The aim is to **verify** that proof.

## Dependencies

- **openai/math**, pinned at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`. This is the `\oaicommit` that the draft cites. Its Lean package `OAI` lives in `lean/`.
- **Lean `v4.34.1`, Mathlib and the other libraries**, all at openai/math's pins, so the versions stay compatible.

Results from openai/math are taken as correct.

### The draft's openai/math inputs and their Lean status (at the pinned commit)

| Input in the draft | Preprint | Lean |
|---|---|---|
| `T_ℓ Ш = 0` (Prop 9.1) | Finiteness of Tate–Shafarevich groups … (Dec 19) | `SAV.AbVar.finite_tateShafarevich`, `OAI/NumberTheory/ShaAV/Comparator.lean` |
| local section theorem (Cor 9.4) | The p-adic section conjecture (Oct 6) | not found in `OAI/` |
| abelian Zilber–Pink (Lemma 7.3) | The Abelian Zilber–Pink Conjecture (Sep 24) | not stated directly. Possibly a special case of the formalized effective Zilber–Pink for mixed Shimura varieties (`OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean`), still to check |
| S: p-adic Schanuel paper, used in Parts II–III | The p-adic Schanuel conjecture (Dec 11) | main theorem `OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank`. The draft uses internal results of S, not this statement |
| M, A: monodromy/periods, adelic comparison | Dec 11 preprints | not found |

We still need to decide how to handle inputs that aren't formalized. One option is to state them as clearly labelled hypotheses, mirroring the preprint statements.

## Workflow

- **Proof iteration happens in this container.**
- **Heavy builds run on DigitalOcean droplets.** That covers openai/math and its dependency tree. The droplets produce `.lake` build artifacts, which we pull back here and reuse.
- **Mathlib oleans** come from `lake exe cache get`.

## Building

```
lake update   # only when changing pins
lake build
```

## Layout

- `SectionConjecture.lean`: root module.
- `SectionConjecture/`: the formalization.
