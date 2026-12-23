import SectionConjecture.Masser.S8.Core.Siegel
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.GridInterpolation

/-!
# S8a. Liouville's inequality for the auxiliary polynomial (Masser 1984, Lemma 15)

A nonzero value of the auxiliary polynomial at an algebraic point of degree `≤ d` and
height `≤ H` is at least `exp (-c (|κ| d' + X + d' c))` in absolute value, where
`c = 3 + d + H`, `d' = |κ| L'` is the total degree and `e^X` bounds the coefficients
(`GridInterpolation.exp_le_norm_aeval`, the product formula). This replaces S2a.
-/

open MvPolynomial OAI.NumberTheory.Transcendence Arith Real

namespace SectionConjecture.Masser.S8a

noncomputable section

/-- A family with entries in a number field of degree `≤ d` and height `≤ H` has height
cost `≤ 3 + d + H`. -/
theorem hasBoundedHeightCost_of_mem {κ : Type} [Finite κ] {y : κ → ℂ}
    {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F] (hy : ∀ k, y k ∈ F) {d : ℕ}
    (hF : Module.finrank ℚ F ≤ d) {H : ℝ} (hH : affineHeight y ≤ H) :
    HasBoundedHeightCost y (3 + d + H) := by
  have hle : IntermediateField.adjoin ℚ (Set.range y) ≤ F :=
    IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hy)
  have hdeg : jointDegree y ≤ d :=
    (IntermediateField.finrank_le_of_le_right hle).trans hF
  refine ⟨Set.finite_range y, (jointDegree_pos_iff_of_finite (Set.finite_range y)).mpr
    fun k => isAlgebraic_of_mem (hy k), ?_⟩
  unfold heightCost
  have : (jointDegree y : ℝ) ≤ d := by exact_mod_cast hdeg
  linarith

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Liouville's inequality for `boxPoly`. -/
theorem exp_le_norm_box {L' : ℕ} (x : (κ → Fin (L' + 1)) → ℤ) {X c : ℝ} (hX : 0 ≤ X)
    (hx : ∀ j, |(x j : ℝ)| ≤ exp X) {y : κ → ℂ} (hy : HasBoundedHeightCost y c)
    (hne : ∑ j, (∏ k, y k ^ (j k : ℕ)) * x j ≠ 0) :
    exp (-(c * (Fintype.card κ * ((Fintype.card κ * L' : ℕ) : ℝ) + X +
      ((Fintype.card κ * L' : ℕ) : ℝ) * c))) ≤
      ‖∑ j, (∏ k, y k ^ (j k : ℕ)) * x j‖ := by
  rw [← aeval_boxPoly] at hne ⊢
  have hp : IntMvSize ((Fintype.card κ * L' : ℕ) : ℝ) X (boxPoly x) :=
    ⟨by exact_mod_cast totalDegree_boxPoly_le x, abs_coeff_boxPoly_le x hx⟩
  exact GridInterpolation.exp_le_norm_aeval hp hX hy hne

end

end SectionConjecture.Masser.S8a
