import SectionConjecture.LogBound.CostedLists.Envelope

/-!
# A sufficient budget for the initial list

The ordinary test of §17.3 with a height multiplier that is fixed at each list depth.
-/

namespace SectionConjecture.LogBound.OrdinaryLevels

noncomputable section

open CostedLists

/-- The constant entering the final cost depends only on the
ground degree. The height multiplier enters the other constant,
which determines how late the packet must be. -/
def budget (F L : ℝ) : Envelope where
  F := max 1 F
  C := 1 + 2 * |L|
  degree := 0
  one := le_max_left _ _
  nonneg := by positivity

/-- The ordinary row fits this budget for any nonnegative
ground degree. There is no restriction on the height constant. -/
theorem fits {F : ℝ} (hF : 0 ≤ F) (L : ℝ) :
    F * (2 * L) ≤ (budget F L).F * (budget F L).C ^ 2 := by
  have h : 1 ≤ 1 + 2 * |L| := le_add_of_nonneg_right (by positivity)
  have hl : 2 * L ≤ 1 + 2 * |L| := by linarith [le_abs_self L]
  exact (mul_le_mul_of_nonneg_left (hl.trans (le_self_pow₀ h (by decide : 2 ≠ 0))) hF).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 F) (sq_nonneg _))

end
end SectionConjecture.LogBound.OrdinaryLevels
