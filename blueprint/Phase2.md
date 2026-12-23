# Phase 2: proving the inputs

Phase 1 proves the section conjecture over number fields from two results of openai/math that
are not formalized there. Phase 2 proves them. Each one is a goal in
`SectionConjecture/Phase2/` with the label `area:phase-2`.

**Phase 1 comes first.** Its goals have the label `priority`. Take a phase-2 goal only when
no priority goal is free (AGENTS.md, step 2). Otherwise the rules are the same: claim,
draft pull request, reduce large goals to smaller lemmas, use what the dependencies prove.

| Goal | Input it proves | Source |
|---|---|---|
| `Phase2.pAdicSectionConjecture` | `OpenAIInputs.pAdicSection` | openai/math, *The p-adic section conjecture* (6 October 2026), Theorem `thm:section`: `.lake/packages/OAI/preprints/The-p-adic-section-conjecture-October-6-2026/` |
| `Phase2.relativeAbelianZP` | `OpenAIInputs.relativeAbelianZP` | openai/math, *The Abelian Zilber–Pink Conjecture* (24 September 2026), Theorem `thm:nondensity`: `.lake/packages/OAI/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/` |

The statements are the definitions in `SectionConjecture/Inputs/`. They are frozen and were
reviewed for phase 1 (`blueprint/InputReviews.md`). The docstrings there also say what the
dependencies already have.

When a goal here is proved, maintainers remove the input from the main theorem's
hypotheses.

## Already proved

The main theorem first assumed five classical theorems as well (`ClassicalInputs`). They are
proved, and `Phase2.classicalInputs` collects the proofs, so the main theorem no longer assumes
them.

| Proof | Field of `ClassicalInputs` | Source |
|---|---|---|
| `Phase2.jacobiansExist` | `jacobians` | Weil; J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Cornell–Silverman, eds., 1986) |
| `Standard.integralEndomorphisms` | `logarithm.integral` | J. S. Milne, *Abelian Varieties*, v1.1, Theorem 9.14 |
| `Standard.faltings_semisimplicity` | `logarithm.semisimple` | Faltings; Milne, *Abelian Varieties*, Theorem 19.2 |
| `Standard.faltings_commutant` | `logarithm.commutant` | Faltings; Milne, *Abelian Varieties*, Theorem 19.3 |
| `Phase2.bogomolov` | `logarithm.scalar` | F. A. Bogomolov, *Points of finite order on an abelian variety*, Izv. Akad. Nauk SSSR 44 (1980), §2, Theorem 3 |
