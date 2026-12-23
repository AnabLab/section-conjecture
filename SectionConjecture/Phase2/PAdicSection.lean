import SectionConjecture.Inputs.OpenAI
import SectionConjecture.PartI.PointSection
import SectionConjecture.Standard.PopStix
import SectionConjecture.Standard.Koenigsmann
import SectionConjecture.Phase2.Coarsening
import SectionConjecture.Phase2.HorizontalSection
import SectionConjecture.Phase2.LocalSection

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

open _root_.ValuationSubring

/-- **Large, needs further decomposition.** The completion theorem of openai/math,
*The p-adic section conjecture* (6 October 2026), Theorem `thm:completion`
(`build/sections/01-introduction.tex`, lines 109–124), in the valuation topology.
For a rank-one prolongation of the p-adic valuation, every element of the chosen
algebraic closure belongs to the closure of the maximal unramified extension.
Here `IsCoatom` means that the valuation is nontrivial and its only strict
coarsening is the trivial valuation. The nonzero radii in the value group give
the neighborhood basis used in this density statement. -/
theorem dense_unramified_of_pAdic (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) :
    ∀ x b : Ω F, b ≠ 0 → ∃ y ∈ IntermediateField.fixedField (inertiaKernel k F),
      W.valuation (x - y) < W.valuation b := by
  sorry

/-- **Surjectivity in the p-adic section conjecture.** Section 7 of openai/math,
*The p-adic section conjecture* (6 October 2026), proof of Theorem `thm:section`.
Starting with the Pop–Stix valuation, take the largest coarsening where `p`
remains a nonunit. If this has rank one, the completion theorem gives a
birational lift and Koenigsmann's theorem gives the desired point directly.
Otherwise inverting `p` yields a nontrivial horizontal valuation, and the
section forces the corresponding place to be rational. -/
theorem exists_isPointSection_of_pAdic (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F) :
    ∃ P : Place k F, P.IsRational ∧ IsPointSection k F P s := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨W, hw, hp, hs⟩ := Standard.pop_stix_localization p k F hF hg s
  obtain ⟨V, hWV, hD, hV⟩ := exists_stable_coarsening p W hp
  have hint (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) :
      algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ V := hWV (hw a ha)
  have hl (g : GK k F) : ∃ σ ∈ decompositionSubgroup F V, (σ : Pi1 k F) = s.toHom g := by
    obtain ⟨σ, hσ, he⟩ := exists_decomposition_lift_of_fixedField_invariant s W hs g
    exact ⟨σ, hD hσ, he⟩
  rcases hV with ⟨hpV, hne⟩ | ⟨hpV, hr⟩
  · exact exists_isPointSection_of_horizontal_valuation hF s V hne
      (algebraMap_mem_of_inv_p_mem p V hint hpV) hl
  · have hd := dense_unramified_of_pAdic p k F hF hg V hint hpV hr
    obtain ⟨t, ht, he⟩ := exists_birational_lift s V hl (eq_one_of_dense_fixedField V hd)
    obtain ⟨P, hP, U, hu, htU⟩ := Standard.koenigsmann_birational_section p k F hF t ht
    exact ⟨P, hP, U, hu, fun g => ⟨t g, htU g, he g⟩⟩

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
