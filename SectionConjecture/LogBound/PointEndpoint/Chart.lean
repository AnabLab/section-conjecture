import SectionConjecture.LogBound.PointEndpoint.Restriction
import SectionConjecture.LogBound.PointEndpoint.Slope

/-!
# The endpoint block of the marked point

Trperiod 981–1009. Work with a finite list of regular functions
on one chart, one tuple of substituted inputs and prescribed roots
in the field of the scalar tape.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointEndpoint

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open PointRoots MovingGates LocalSplitting
open scoped Classical

variable {I J K T : Type} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {φ : K →+* qbar} {N : ℕ}

/-- The series of the endpoint coordinates, before and after marking.
The original chart axes all receive ordinary inputs. -/
structure Chart (T : Type) (φ : K →+* qbar) (s : Subst I J qbar) (N : ℕ) where
  f : T → Puiseux I qbar
  nonneg : ∀ t i, i ∈ (f t).support → 0 ≤ i
  moved : s.moved = Finset.univ
  defined : ∀ t a, (f t).coeff a ∈ Set.range φ
  inputs : ∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ
  P : T → K
  nonzero : ∀ t, P t ≠ 0
  root : ∀ t, φ (P t ^ N) = (f t).coeff 0

namespace Chart

variable {s : Subst I J qbar} (D : Chart T φ s N)

/-- The full substituted endpoint, including its constant. -/
def read (t : T) : Puiseux J qbar := s.run (D.f t)

theorem constant (t : T) : (D.read t).coeff 0 = φ (D.P t ^ N) :=
  (coeff_run_zero s _).trans (D.root t).symm

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem initial (t : T) : (D.f t).coeff 0 ≠ 0 := by
  rw [← D.root]
  exact (map_ne_zero φ).mpr (pow_ne_zero _ (D.nonzero t))

theorem inside (t : T) : D.read t ∈ Set.range (up φ) :=
  run_mem φ s (D.f t) (D.defined t) D.inputs

/-- The tape uses the relative displacement with coefficients in K. -/
def motion (t : T) : Puiseux J K := down φ (relative (D.read t))

theorem based_motion (t : T) : Based (D.motion t) :=
  based_down φ (D.inside t) (run_support_nonneg s (D.nonneg t))

theorem unfold_motion (t : T) :
    up φ (HahnSeries.C (D.P t ^ N) * (1 + D.motion t)) = D.read t := by
  rw [map_mul, up_C, map_add, map_one, motion, recover φ (D.inside t), ← D.constant]
  exact factor _ (by rw [constant]; exact (map_ne_zero φ).mpr (pow_ne_zero _ (D.nonzero t)))

end Chart

end
end SectionConjecture.LogBound.PointEndpoint
