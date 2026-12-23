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

## Abelian Zilber–Pink and sequences

The source throughout is *The Abelian Zilber–Pink Conjecture* (24 September 2026),
in `build/sections/` under the preprint directory above. The absolute statement is
`Phase2.abelianZP` (§1, `thm:nondensity`). The relative statement applies it to the
abelian variety of the ambient subgroup.

In §2, `prop:sequence-implies-nondensity`, one can choose the cosets **before**
passing to an isogeny. The dimension of each subgroup is unchanged by an isogeny.
`GenericSequence.lean` extracts algebraic points converging to the generic point of
$X$, using first countability over the countable field. It divides on each subgroup
to choose a torsion translate and fixes the dimension on a subsequence. Translating
a subgroup gives a closed set missing part of $X$, so each point can be chosen
outside all earlier translates. This last condition is only needed on the original
sequence. The images of the translates need not be distinct.

`HeightQuotient.lean` tests boundedness on positive-dimensional quotient abelian
varieties, including quotients with disconnected kernel. Each quotient comes with
a projective embedding. For boundedness and divergence the logarithmic projective
height is interchangeable with a symmetric ample canonical height by ample comparison
and the bounded difference between Weil and canonical heights for a symmetric bundle.
The comparison is only needed for each fixed quotient. It remains to formalize this
comparison and the following two applications of §2, `lemma:height-decomposition`.

* If all quotient heights diverge, the isogeny in the decomposition cannot have a
  low factor. Its projection to that factor would give a bounded quotient on a
  subsequence. Use §4, `thm:all-high`.
* Otherwise we have a bounded quotient $Q$ and divergence on every larger-dimensional
  quotient. Compose an isogeny back from the product with the quotient map to $Q$.
  If it is nonzero on any high factor, take the fastest such factor. Its contribution
  has norm at least a positive constant times the square root of its scale by
  `eq:sequence-nondegenerate`. All slower terms are little-oh of that square root.
  This contradicts boundedness of the fixed multiple of the points on $Q$.
  Thus the low factor surjects onto $Q$, and its dimension equals $\dim Q$ since
  its projection is bounded. Use the low-factor argument at the end of §8.

Both cases still need the scaled Lie projectors and the enlarged products in
`prop:sequence-implies-nondensity`. The strict dimension bound on the cosets gives
the forbidden codimension. The normalized slower coordinates copied into each
larger product tend to zero, so the complementary projector still sends the
normalized points to zero. This contradicts §2, `thm:sequence`.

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
