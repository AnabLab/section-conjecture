import SectionConjecture.LogBound.PassiveWindows.NativeSource

/-!
# Scalar and geometric calibration on the marked windows

Proof-NativePanel §4 and trcal. Each marking contributes a full
block of windows in any arithmetic order. The scalar comparison
and the geometric comparison both use the source signal. Their
mean square is unchanged by repeating every marking the same
number of times. The moving array errors are handled separately.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open Flags

variable {n M P : ℕ} (e : Fin n ≃ Fin M × Fin P)

/-- Every error on the marking alone has the same normalized square
sum on the arithmetic list. The list order may interleave markings. -/
theorem meanSq_markings [NeZero P] (f : Fin M → ℝ) :
    meanSq (fun i => f (e i).1) = meanSq f := by
  have hn : (n : ℝ) = M * (P : ℝ) := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    exact_mod_cast hc
  have hp : (P : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
  unfold meanSq
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hn, mul_inv_rev]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

/-- Pass from a full-array sum to an error in units of the original
source divisor. The assertion only needs a positive window count. -/
theorem rms_markings [NeZero P] {R ε : ℝ} (hr : 0 < R) (he : 0 ≤ ε)
    (f : Fin M → ℝ) (hf : ∑ j, f j ^ 2 ≤ M * (ε * R) ^ 2) :
    rms (fun i => f (e i).1 / R) ≤ ε := by
  refine Real.sqrt_le_iff.mpr ⟨he, ?_⟩
  rw [meanSq_markings e (fun j => f j / R)]
  rcases Nat.eq_zero_or_pos M with h | h
  · subst M
    simp [meanSq, sq_nonneg]
  have hm : (0 : ℝ) < M := by exact_mod_cast h
  simp only [meanSq, div_pow, ← Finset.mul_sum, ← Finset.sum_div]
  rw [inv_mul_le_iff₀ hm, div_le_iff₀ (sq_pos_of_pos hr), mul_assoc, ← mul_pow]
  exact hf

/-- The chart at the given arithmetic position must refer to its
prescribed lift. This gives the geometric estimate with the lift
reading in the original order, including any permutation at infinity. -/
theorem rms_calibrated [NeZero P] {R ε : ℝ} (hr : 0 < R) (he : 0 ≤ ε)
    {Γ : Type} (lift : Fin M → Γ) {index : Fin n → Γ}
    (hi : ∀ i, lift (e i).1 = index i) (X : Γ → ℝ)
    (f : Fin M → ℝ) (hf : ∑ j, (f j - X (lift j) * R) ^ 2 ≤ M * (ε * R) ^ 2) :
    rms ((fun i => f (e i).1 / R) - X ∘ index) ≤ ε := by
  have h := rms_markings e hr he (fun j => f j - X (lift j) * R) hf
  simpa only [sub_div, hi, mul_div_cancel_right₀ _ hr.ne', Pi.sub_def, Function.comp_def] using h

end
end SectionConjecture.LogBound.PassiveWindows
