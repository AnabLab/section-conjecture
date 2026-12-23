import SectionConjecture.LogBound.Flags.Increments
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric

/-!
# Relative volume laws in signal units

Section 22 (`sec:row5`) and §23.7. Use the local metric
identity and tail scaling of [S], in the Lean implementation
`Schanuel.ShiftedLattice`. In the variable q/R the directed
increment is divided by R and the integrated area by R².
-/

open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open MeasureTheory Set Filter Topology

namespace SectionConjecture.LogBound.Volume

noncomputable section

open Flags

variable {X : Type*} [Lattice X] [Book X] {R : ℝ}

section Light

variable [Light X]

/-- One directed threshold measurement. -/
def directed (hR : 0 < R) (x y : X) : Increment where
  F q := call x y (R * q) / R
  integrable := by
    refine (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr ?_
    exact Integrable.div_const ((integrableOn_Ioi_comp_mul_left_iff (call x y) 0 hR).mpr
      (integrable_call_Ioi ..)) R
  nonneg q _ := div_nonneg (call_nonneg ..) hR.le
  anti _ _ _ h := div_le_div_of_nonneg_right (call_anti x y
    (mul_le_mul_of_nonneg_left h hR.le)) hR.le
  lip q r _ h := by
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hR]
    exact (call_sub_le x y (mul_le_mul_of_nonneg_left h hR.le)).trans_eq (by ring)

/-- In normalized volume notation the shift on the second operand
has negative sign. -/
theorem directed_eq (hR : 0 < R) (x y : X) (q : ℝ) :
    (directed hR x y).F q = (vol (x ⊔ shift y (-(R * q))) - vol x) / R := by
  change call x y (R * q) / R = _
  rw [call_eq_gap, gap, sup_comm]

/-- Tail beyond a signal cutoff, including the factor two. -/
theorem directed_tail (hR : 0 < R) (x y : X) (M : ℝ) :
    2 * (∫ q in Ioi M, (directed hR x y).F q) =
      (tail x y (R * M) / R) ^ 2 := by
  change 2 * (∫ q in Ioi M, call x y (R * q) / R) = _
  rw [integral_div, ← mul_div_assoc, ← tail_sq_scaling x y M hR]
  ring

/-- The integrated area in one direction is the squared normalized tail at zero. -/
theorem directed_area (hR : 0 < R) (x y : X) :
    (directed hR x y).area = (tail x y 0 / R) ^ 2 := by
  rw [Increment.area, integral_Ici_eq_integral_Ioi, directed_tail, mul_zero]

end Light

/-- Both directions give the original normalized squared distance. -/
theorem distance_sq [MetricSpace X] [Priced X] (hR : 0 < R) (x y : X) :
    (dist x y / R) ^ 2 = (directed hR x y).area + (directed hR y x).area := by
  rw [directed_area, directed_area, div_pow, dist_sq_tail, div_pow, div_pow, add_div]

end
end SectionConjecture.LogBound.Volume
