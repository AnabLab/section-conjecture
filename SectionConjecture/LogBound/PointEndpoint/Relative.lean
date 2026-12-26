import SectionConjecture.LogBound.PointArc.Endpoint
import SectionConjecture.LogBound.LocalSplitting.TwoCentres
import SectionConjecture.LogBound.MovingGates.Displacement

/-!
# Normalizing the moving torus coordinates

Trperiod 981–1009. The point of an endpoint is a regular
function on the marked chart. Keep its original power series
and use its own nonzero constant to form a relative displacement.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointEndpoint

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open PointRoots MovingGates LocalSplitting
open scoped Classical

variable {J : Type} (x : Puiseux J qbar)

/-- The chart increment before division by the centre value. -/
def delta : Puiseux J qbar := x - HahnSeries.C (x.coeff 0)

/-- The relative displacement for the binomial branch. -/
def relative : Puiseux J qbar := HahnSeries.C (x.coeff 0)⁻¹ * delta x

theorem delta_zero : (delta x).coeff 0 = 0 := by
  simp [delta]

theorem delta_based (hn : ∀ i ∈ x.support, 0 ≤ i) : Based (delta x) := by
  intro i hi
  have hi' : i ≠ 0 := by
    rintro rfl
    exact hi (delta_zero x)
  refine lt_of_le_of_ne (hn i ?_) (Ne.symm hi')
  simpa [delta, HahnSeries.mem_support, hi'] using hi

theorem based (hn : ∀ i ∈ x.support, 0 ≤ i) : Based (relative x) :=
  (delta_based x hn).mul_left (aground_C _)

theorem factor (hc : x.coeff 0 ≠ 0) :
    HahnSeries.C (x.coeff 0) * (1 + relative x) = x := by
  rw [relative, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one,
    one_mul, delta, add_sub_cancel]

theorem delta_coeff {a : J → ℤ} (ha : a ≠ 0) : (delta x).coeff a = x.coeff a := by
  simp [delta, ha]

variable {I : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (s : Subst I J qbar) (f : Puiseux I qbar)

theorem delta_run : delta (s.run f) = s.run (delta f) := by
  apply sub_eq_iff_eq_add.mpr
  rw [coeff_run_zero, ← s.run_C, ← s.run_add, delta, sub_add_cancel]

end
end SectionConjecture.LogBound.PointEndpoint
