import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A finite convolution inequality

Group the product of two nonnegative sums by the sum of the two
multi-indices. One may drop entire fibres, and discard terms known
to vanish in each remaining fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open Finset

variable {D : Type} [AddMonoid D] [HasAntidiagonal D] [DecidableEq D]
  {s t u : Finset D}

private theorem fibre (a b : D → ℝ)
    (h : ∀ i j, i + j ∈ s → a i ≠ 0 → b j ≠ 0 → i ∈ t ∧ j ∈ u) {d : D} (hd : d ∈ s) :
    (∑ e ∈ t ×ˢ u with e.1 + e.2 = d, a e.1 * b e.2) =
      ∑ e ∈ antidiagonal d, a e.1 * b e.2 := by
  refine sum_subset (fun e he => mem_antidiagonal.mpr (mem_filter.mp he).2) ?_
  intro e he he'
  have h₁ := mem_antidiagonal.mp he
  by_cases h₂ : a e.1 = 0
  · rw [h₂, zero_mul]
  by_cases h₃ : b e.2 = 0
  · rw [h₃, mul_zero]
  have hh := h e.1 e.2 (h₁.symm ▸ hd) h₂ h₃
  exact False.elim (he' (mem_filter.mpr ⟨mem_product.mpr hh, h₁⟩))

omit [HasAntidiagonal D] in
private theorem collect (T : Finset (D × D)) (s : Finset D)
    (w : D × D → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ d ∈ s, ∑ e ∈ T with e.1 + e.2 = d, w e) ≤ ∑ e ∈ T, w e :=
  sum_fiberwise_le_sum_of_sum_fiber_nonneg (s := T) (t := s)
    (g := fun e => e.1 + e.2) (f := w) (fun _ _ => sum_nonneg fun e _ => hw e)

omit [HasAntidiagonal D] [DecidableEq D] [AddMonoid D] in
private theorem rectangle (a b : D → ℝ) (t u : Finset D) :
    (∑ e ∈ t ×ˢ u, a e.1 * b e.2) = (∑ d ∈ t, a d) * (∑ d ∈ u, b d) := by
  rw [sum_product, sum_mul_sum]

/-- Bound a restricted convolution when every nonzero term occurs in
the product of the two prescribed finite sets. -/
theorem paired (a b : D → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i j, i + j ∈ s → a i ≠ 0 → b j ≠ 0 → i ∈ t ∧ j ∈ u) :
    (∑ d ∈ s, ∑ e ∈ antidiagonal d, a e.1 * b e.2) ≤
      (∑ d ∈ t, a d) * (∑ d ∈ u, b d) := by
  have hm := collect (t ×ˢ u) s (fun e => a e.1 * b e.2)
    (fun e => mul_nonneg (ha _) (hb _))
  rw [← rectangle]
  refine le_trans ?_ hm
  exact le_of_eq (sum_congr rfl fun d hd => (fibre a b h hd).symm)

end SectionConjecture.LogBound.InverseChart
