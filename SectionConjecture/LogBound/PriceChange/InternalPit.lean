import SectionConjecture.LogBound.PriceChange.GroupBudget
import SectionConjecture.LogBound.OperandCosts.Internal

/-!
# Internal prices at alternative depths

Trmean 190–202. After deleting the terminal actions only two
pole coordinates remain. Changing the other depths leaves
the pit unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.GroupBudget

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux

variable {K : Type} [Field K] [NumberField K] {I Y : Type} [Fintype I] [Fintype Y]
    {p : Y → ℕ+} (u v : I → GrowthBudget K p) {S T : Y → ℝ}

private theorem change_depth (s : GrowthBudget K p) (a : Y)
    (hs : ∀ y, y ≠ a → s.m y = 0) (h : T a = S a) : s.pit T = s.pit S := by
  rw [GrowthBudget.pit, GrowthBudget.pit, depth, depth]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = a
  · rw [hi, h]
  · rw [hs i hi, Int.cast_zero, mul_zero, mul_zero]

/-- All non-cusp axes are free of poles in both preparations. -/
theorem internal_pit (x y : Y)
    (hu : ∀ j i, i ≠ x → (u j).m i = 0) (hv : ∀ j i, i ≠ y → (v j).m i = 0)
    (hx : T x = S x) (hy : T y = S y) :
    (price u v 0).pit T = (price u v 0).pit S := by
  unfold price
  rw [GrowthBudget.merge_zero, GrowthBudget.pit_merge, GrowthBudget.pit_merge,
    change_depth _ x (sup_one_axis u x hu _) hx, change_depth _ y (sup_one_axis v y hv _) hy]

end
end SectionConjecture.LogBound.PriceChange.GroupBudget
