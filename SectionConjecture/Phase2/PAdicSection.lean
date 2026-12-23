import SectionConjecture.Inputs.OpenAI
import SectionConjecture.PartI.PointSection

/-!
# Phase 2: the p-adic section conjecture

Proves the input `OpenAIInputs.pAdicSection`. See `blueprint/Phase2.md`.

Every rational place has a point section over any field of characteristic zero
(`exists_pointSection_of_charZero`). The rest of Theorem `thm:section` is its injectivity
(`eq_of_isPointSection_of_pAdic`) and its surjectivity (`exists_isPointSection_of_pAdic`),
which Section 7 of the preprint proves separately.

openai/math has no Lean statement of this theorem at the pinned commit (`Inputs/OpenAI.lean`).
Search it and the other dependencies for the ingredients before proving them.
-/

namespace SectionConjecture.Phase2

/-- **Large, needs further decomposition.** Phase 2. Injectivity in the p-adic section
conjecture: a Galois section is a point section for at most one rational place. openai/math,
*The p-adic section conjecture* (6 October 2026), Section 7 (`sec:sections`), proof of the
injectivity in Theorem `thm:section` (`build/sections/07-sections.tex`, lines 185–218).

If `s` is a point section for `a` and `b`, the Abel–Jacobi image of `b` with base point `a`
lies in `⋂ n J(k)`: conjugate sections act alike on the fibres of `[n] : J → J`. This
intersection is zero, because `J(k)` has an open subgroup isomorphic to `ℤ_p^{g [k : ℚ_p]}`
(Mattuck). In positive genus `[b - a] = 0` forces `a = b`.

The number-field case is `pointSection_injective`, with the same Kummer step
(`exists_sub_nsmul_mem_principals_of_isPointSection`) and the finitely generated Mordell–Weil
group in place of Mattuck's theorem. Both that step and
`Place.eq_of_ord_eq_single_sub_single` are stated for number fields only. -/
theorem eq_of_isPointSection_of_pAdic (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F)
    {P Q : Place k F} (hP : P.IsRational) (hQ : Q.IsRational)
    (hsP : IsPointSection k F P s) (hsQ : IsPointSection k F Q s) : P = Q := by
  sorry

/-- **Large, needs further decomposition.** Phase 2. Surjectivity in the p-adic section
conjecture: every Galois section is a point section for some rational place. openai/math,
*The p-adic section conjecture* (6 October 2026), Section 7 (`sec:sections`), proof of the
surjectivity in Theorem `thm:section` (`build/sections/07-sections.tex`, lines 131–183).

By the localization theorem of Pop–Stix (preprint version, Theorem 26), the image of `s` lies
in the decomposition group of a valuation `w` of `k(X)` extending the `p`-adic valuation,
and `w` has rank at most two. Rank one is excluded by Lemma `lem:no-rank-one-section`. It
uses Corollary `cor:decomposition`, which follows from Theorem `thm:completion`
(Sections 3–6), and the birational section theorem of Koenigsmann (preprint version,
Proposition 2.4(2)). In rank two, the coarsening is trivial on `k`, so `w` has type `2h`
over a closed point `a`. The surjection of `s` onto `G_k` makes `a` rational, and the
section is the point section of `a` (Pop–Stix, Section 6.1). -/
theorem exists_isPointSection_of_pAdic (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F) :
    ∃ P : Place k F, P.IsRational ∧ IsPointSection k F P s := by
  sorry

/-- Phase 2. The p-adic section conjecture: openai/math, *The p-adic section conjecture*
(6 October 2026), Theorem `thm:section` (`build/sections/01-introduction.tex`, l. 31). For
every finite extension `k/ℚ_p` and every smooth proper geometrically connected curve `X/k` of
genus at least two, the point map `X(k) → {sections}/π₁(X_k̄)` is bijective. The preprint is
in the openai/math package:
`.lake/packages/OAI/preprints/The-p-adic-section-conjecture-October-6-2026/`.

Rational places have point sections in characteristic zero
(`exists_pointSection_of_charZero`). Uniqueness is `eq_of_isPointSection_of_pAdic` and
existence is `exists_isPointSection_of_pAdic`. -/
theorem pAdicSectionConjecture : PAdicSectionConjecture := by
  intro p _ k _ _ _ F _ _ hF hg
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  refine ⟨fun s => ?_, fun P hP => exists_pointSection_of_charZero k F hP⟩
  obtain ⟨P, hP, hsP⟩ := exists_isPointSection_of_pAdic p k F hF hg s
  exact ⟨P, ⟨hP, hsP⟩, fun Q ⟨hQ, hsQ⟩ =>
    eq_of_isPointSection_of_pAdic p k F hF hg s hQ hP hsQ hsP⟩

end SectionConjecture.Phase2
