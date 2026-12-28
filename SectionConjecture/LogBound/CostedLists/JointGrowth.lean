import SectionConjecture.LogBound.CostedLists.Envelope

/-!
# A common logarithmic factor for the packet

Trchoice 48–100. Choose the constants and the degree from the finite
list of gate estimates. The factor in the price of the rows is five
times the growth used for the gates. The individual estimates can be
specialized to a packet and its labels after choosing that growth.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CostedLists.Envelope

open Finset

variable {I : Type} [Fintype I]

/-- Select the envelope before the packet. The sum allows a lead budget
to charge both the moving and the pure time terms at the same scale. -/
theorem joint_growth (F : ℝ) (C : I → ℝ) (d : I → ℕ) :
    ∃ e : Envelope, F ≤ e.F ∧ ∀ k : ℝ, 1 ≤ k →
      ∃ G : ℝ, 1 ≤ G ∧ 5 * G ≤ e.C * (1 + Real.log k) ^ e.degree ∧
        ∀ (s : Finset I) (a : I → ℝ), (∀ i ∈ s, a i ≤ C i * (1 + Real.log k) ^ d i) →
          ∑ i ∈ s, a i ≤ G := by
  let D := univ.sup d
  let B := 1 + ∑ i, |C i|
  have hB : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨⟨max 1 F, 5 * B, D, le_max_left _ _, by linarith⟩, le_max_right _ _, ?_⟩
  intro k hk
  have hx : 1 ≤ 1 + Real.log k := le_add_of_nonneg_right (Real.log_nonneg hk)
  have hp := one_le_pow₀ hx (n := D)
  refine ⟨B * (1 + Real.log k) ^ D, one_le_mul_of_one_le_of_one_le hB hp,
    (mul_assoc _ _ _).ge, ?_⟩
  intro s a ha
  calc
    _ ≤ ∑ i ∈ s, |C i| * (1 + Real.log k) ^ D := by
      refine sum_le_sum fun i hi => (ha i hi).trans ?_
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hx (le_sup (f := d) (mem_univ i)))
        (pow_nonneg (zero_le_one.trans hx) _) (abs_nonneg _)
    _ ≤ B * (1 + Real.log k) ^ D := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => abs_nonneg _)).trans
          (le_add_of_nonneg_left zero_le_one)) (zero_le_one.trans hp)

end SectionConjecture.LogBound.CostedLists.Envelope
