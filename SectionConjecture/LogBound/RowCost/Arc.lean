import SectionConjecture.LogBound.Flags.Schedule

/-!
# Separate place estimates for the two arc rows

Equations (23.2) and (23.3) (`eq:ra5`, `eq:rp5`) and
addendum `prop:234`. The slow ramp is a cost at infinity.
The upper bound at p is pointwise under every receiver law.
-/

namespace SectionConjecture.LogBound.RowCost

noncomputable section

open Filter Topology Scales Flags

variable {B : Band} {k a s : ℝ}

/-- The four contributions at infinity before absorbing the
subpower factors. -/
def arch (B : Band) (k a s : ℝ) : ℝ :=
  k⁻¹ + k ^ (6 * B.upper) / k ^ s + (k ^ a)⁻¹ + k ^ (1 - B.lower / 2) / k ^ s

/-- The pole and slope terms at the receiver, with the new
slopes zero there. -/
def localBound (B : Band) (k a s : ℝ) : ℝ :=
  k ^ a * (k⁻¹ + k ^ (6 * B.upper) / k ^ s)

/-- Absorb the shared factors in the first exponent of (23.2).
The other two terms come from the t and ramp variables. -/
theorem arch_le (hk : 1 ≤ k) (ha : B.admits a s) :
    arch B k a s ≤ 2 * k ^ (9 * B.upper - 1) + k ^ (-B.lower) +
      k ^ (1 - B.lower / 2 - s) := by
  have h : 0 < k := zero_lt_one.trans_le hk
  have hu : 0 < B.upper := div_pos B.gamma.1 (by norm_num)
  rw [arch, ← Real.rpow_neg_one, ← Real.rpow_neg h.le, ← Real.rpow_sub h,
    ← Real.rpow_sub h]
  have h₁ := Real.rpow_le_rpow_of_exponent_le hk
    (show (-1 : ℝ) ≤ 9 * B.upper - 1 by linarith)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hk (B.admitted_common ha).slope
  have h₃ := Real.rpow_le_rpow_of_exponent_le hk (neg_le_neg ha.1.1)
  linarith only [h₁, h₂, h₃]

/-- At the finite place the factor k^a applies to both terms.
There is no sheet density or ramp penalty in (23.3). -/
theorem localBound_eq (B : Band) (hk : 1 ≤ k) :
    localBound B k a s = k ^ (a - s + 6 * B.upper) + k ^ (a - 1) := by
  have h : 0 < k := zero_lt_one.trans_le hk
  rw [localBound, mul_add, ← Real.rpow_neg_one, ← Real.rpow_sub h,
    ← Real.rpow_add h, ← Real.rpow_add h, add_comm]
  rw [show a + (6 * B.upper - s) = a - s + 6 * B.upper by ring, sub_eq_add_neg a 1]

end
end SectionConjecture.LogBound.RowCost
