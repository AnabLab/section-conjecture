import SectionConjecture.LogBound.RaySizes.Signal

/-!
# Uniformity of all squared anchor costs

Theorem 17.4 and §20. The uniformity in the errors comes from a
bound depending only on the cap and the exponent in the order
bound. The index of a subgroup, its presentation, and the
chosen marking need no separate estimate.
-/

namespace SectionConjecture.LogBound.RaySizes

noncomputable section
open Flags
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} {D : Chain A}
    {c : Chart A n} {p q : Profile}

/-- Uniform upper bound from the order of the ambient group. -/
theorem energy_le [Finite A] (D : Chain A) (cap : ℕ) :
    energy D cap ≤ Real.log (Nat.card A : ℝ) * (cap : ℝ) ^ 2 := by
  rw [energy, ← telescope (Real.log (Nat.card A : ℝ)) (le_refl cap)]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [ite_eq_left (show j + 1 ≤ cap from Finset.mem_range.mp hj)]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by positivity)
  · exact_mod_cast Nat.card_pos (α := D (j + 1))
  · exact_mod_cast Nat.card_le_card_of_injective
      (D (j+1)).subtype (D (j+1)).subtype_injective

/-- No dependence on the dyadic level or the small tolerance.
The conclusion includes every subgroup chain, without requiring
the different chains to share one adapted basis. -/
theorem cost_le [Finite A] (D : Chain A) (cap : ℕ) (t : ℝ) {k N : ℕ}
    (hk : 1 < k) (hN : Nat.card A ≤ k ^ N) :
    cost D cap k t ≤ t ^ 2 * (N * (cap : ℝ) ^ 2) := by
  have hl := Real.log_pos (show (1 : ℝ) < k by exact_mod_cast hk)
  have he : Real.log (Nat.card A : ℝ) ≤ (N : ℝ) * Real.log (k : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log
    · exact_mod_cast Nat.card_pos (α := A)
    · exact_mod_cast hN
  calc
    cost D cap k t ≤ t ^ 2 / Real.log (k : ℝ) *
        (N * Real.log (k : ℝ) * (cap : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left ((energy_le D cap).trans
        (mul_le_mul_of_nonneg_right he (sq_nonneg _))) (by positivity)
    _ = _ := by field_simp

end
end SectionConjecture.LogBound.RaySizes
