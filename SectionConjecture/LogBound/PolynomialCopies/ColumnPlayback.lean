import SectionConjecture.LogBound.PolynomialCopies.ColumnLifts
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagNormBounds

/-!
# Comparing the packed finite code with a prescribed family of Taylor columns

The comparison needs only the original scalar inputs and one column
for each copy. All unused Hasse derivatives vanish on both sides.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PolynomialCopies

open OAI.NumberTheory.Transcendence PolyAction Matrix MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {I : Type} [Fintype I] [DecidableEq I] (s : Shape) (h : 1 < s.D) (y : s.Y)
    (p : s.O → s.S → MonomialWeights s.Q) (w : s.O → I → MonomialWeights s.Q)
    (P : s.O → (s.S → ℂ) →ₗ[ℂ] MvPolynomial s.Q ℂ) (M : s.O → I → MvPolynomial s.Q ℂ)
    (v : s.Q → ℂ) (c : ℂ)

local notation "T" => model s h y I

/-- Uniform coefficient errors persist after packing, including on all unused axes. -/
theorem columnLifts_dist {δ : ℝ} (hδ : 0 ≤ δ)
    (scalarDist : ∀ o j m, dist (coeff m (lift (s.index j) (p o j) v))
      (coeff m (c • P o (Pi.single j 1))) ≤ δ)
    (copyDist : ∀ o i m, dist (coeff m (lift s.D (w o i) v)) (coeff m (c • M o i)) ≤ δ)
    (o : s.O) (j : (T).In) (m : s.Q →₀ ℕ) :
    dist (coeff m ((T).lifts (code s h y p w) v o j))
      (coeff m ((c • columnLifts s h y P M) o j)) ≤ δ := by
  rcases j with j | j
  · exact scalarDist o j m
  · change dist (coeff m (lift ((T).level (.inr j)) (code s h y p w o (.inr j)) v))
      (coeff m (c • columnLifts s h y P M o (.inr j))) ≤ δ
    by_cases he : ∃ i : I, axis (Y := s.Y) s.d i = j
    · obtain ⟨i, rfl⟩ := he
      rw [polynomial, order, columnLifts_axis]
      exact copyDist o i m
    · rw [inactive s h y p w o j he, columnLifts_supported s h y P M o j he, smul_zero]
      simpa [lift, qLift] using hδ

/-- The exponent depends on the fixed shape. No hypothesis on coefficients
is needed for the extra polynomial variables used to pack the copies. -/
theorem columnModel_dist (I : Type) [Fintype I] [DecidableEq I] :
    ∃ N : ℕ, ∀ (H : ℝ), 2 ≤ H → ∀ {δ : ℝ}, 0 ≤ δ →
      ∀ (p : s.O → s.S → MonomialWeights s.Q) (w : s.O → I → MonomialWeights s.Q)
        (P : s.O → (s.S → ℂ) →ₗ[ℂ] MvPolynomial s.Q ℂ) (M : s.O → I → MvPolynomial s.Q ℂ)
        (v : s.Q → ℂ) (c : ℂ), ‖v‖ ≤ H →
      (∀ o j m, dist (coeff m (lift (s.index j) (p o j) v))
        (coeff m (c • P o (Pi.single j 1))) ≤ δ) →
      (∀ o i m, dist (coeff m (lift s.D (w o i) v)) (coeff m (c • M o i)) ≤ δ) →
      ∀ i j, dist (((model s h y I).flag (code s h y p w) v).val i j)
        (((model s h y I).model v (c • columnLifts s h y P M)).val i j) ≤ H ^ N * δ := by
  obtain ⟨N, hN⟩ := (model s h y I).lip_model
  refine ⟨N, fun H hH {δ} hδ p w P M v c hv hs hm => ?_⟩
  exact hN H hH hδ hv (columnLifts_dist s h y p w P M v c hδ hs hm)

end SectionConjecture.LogBound.PolynomialCopies
