import SectionConjecture.LogBound.MovingGates.PoweredArc
import SectionConjecture.LogBound.PointRoots.Rename

/-!
# The scalar arc in root coordinates

Trperiod 981–1009 and Proof-OrdinaryRun §§6 and 9.1. The time and
error arguments are ordinary powers of the local root coordinates.
Subtract the centre before computing the cost of the series.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointArc

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MarkedCharts
open scoped Classical

variable {I L K : Type} [Field K] [Fintype I] (c : ℕ → K) (ι : I ↪ L)
  (e : L → ℕ+) (t b : I) (n : ℕ)

/-- Remove the centre of the truncated coordinate. -/
def tail (m : ℕ) : K := if m = 0 then 0 else c m

/-- The additive displacement on the active time and error slots. -/
def raw : MvPowerSeries I K :=
  (∑ m ∈ Finset.range (n + 1), MvPowerSeries.C (tail c m) *
      (MvPowerSeries.X t ^ (e (ι t) : ℕ)) ^ m) +
    MvPowerSeries.X b ^ (e (ι b) : ℕ)

/-- Insert only the active slots. In particular neither ramp axis is needed. -/
def change : Puiseux L K :=
  Puiseux.rename ι (sew I K (raw c ι e t b n))

/-- Relative displacement of the scalar coordinate at its initial value. -/
def relative : Puiseux L K :=
  HahnSeries.C (c 0)⁻¹ * change c ι e t b n

/-- Factor the original coordinate without altering the error term. -/
theorem factor (hc : c 0 ≠ 0) :
    HahnSeries.C (c 0) * (1 + relative c ι e t b n) =
      HahnSeries.C (c 0) + change c ι e t b n := by
  rw [relative, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

omit [Fintype I] in
theorem constant_raw : MvPowerSeries.constantCoeff (raw c ι e t b n) = 0 := by
  have h : MvPowerSeries.constantCoeff (MvPowerSeries.X t ^ (e (ι t) : ℕ) :
      MvPowerSeries I K) = 0 := by
    rw [map_pow, MvPowerSeries.constantCoeff_X, zero_pow (e (ι t)).pos.ne']
  rw [raw, map_add, map_pow, MvPowerSeries.constantCoeff_X, zero_pow (e (ι b)).pos.ne',
    add_zero, map_sum]
  apply Finset.sum_eq_zero
  intro m _
  rw [map_mul, map_pow, h]
  by_cases hm : m = 0
  · simp [hm, tail]
  · rw [zero_pow hm, mul_zero]

theorem based_change : Based (change c ι e t b n) := by
  apply PointRoots.based_rename
  intro i hi
  rw [HahnSeries.mem_support] at hi
  refine lt_of_le_of_ne (Classical.byContradiction fun h => hi (coeff_sew_of_not_nonneg _ h)) ?_
  rintro rfl
  exact hi ((coeff_zero_sew _).trans (constant_raw c ι e t b n))

theorem based_relative : Based (relative c ι e t b n) :=
  (based_change c ι e t b n).mul_left (aground_C _)

theorem free_relative {j : L} (hj : j ∉ Set.range ι) :
    relative c ι e t b n ∈ ScalarGates.freeOf j :=
  Subring.mul_mem _ (ScalarGates.C_mem_freeOf _ _) (PointRoots.free_rename ι hj)

end
end SectionConjecture.LogBound.PointArc
