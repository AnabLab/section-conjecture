import SectionConjecture.LogBound.ScheduleFields.Net

/-!
# One more event on the actual replica

Section 23.8. Add a condition valid at all sufficiently late
replicas of a sufficiently late scale. Both thresholds are
allowed to depend on the chosen experiment.
-/

namespace SectionConjecture.LogBound.Simultaneous

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec SurfaceMetric LimitStates Schanuel.MovingFlags
open Filter Topology
open scoped UpperHalfPlane
open Flags RetainedTests Variation ScheduleFields ScheduleFields.Frame ScheduleFields.Frame.Budget

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}

open HodgeBounds HodgeBounds.Lift Amplitude
open Schanuel ShiftedLattice
local instance : Rebate := Rebate.holds

variable {F : Frame r N} {b : F.Budget d} {a c : ℝ} {h : b.Radii c}

attribute [local instance] RetainedTests.Checks.small Net.finite

variable (T : Net h a) {P : ℕ → ℕ → Prop}
    (hP : ∀ᶠ i in F.Z.U, ∀ᶠ m in atTop, P i m)

/-- Add one requirement at each replica. Its threshold can
depend on the entire finite list for this scale. No change to
the realized field tests, amplitudes or fee. -/
def tighten : Net h a where
  T := {
    valid := T.T.valid
    eligible := T.T.eligible
    I i := Option (T.T.I i)
    ready i x m := match x with
      | none => P i m
      | some j => T.T.ready i j m
    late := by
      filter_upwards [T.T.late, hP] with i hi hp j
      cases j with
      | none => exact hp
      | some j => exact hi j }
  I := T.I
  trial := T.trial

/-- The tightened list imposes precisely the old tests and
the one additional event at the original replica number. -/
theorem ready_iff (u : ℕ → ℕ) (i m : ℕ) :
    (∀ j, ((tighten T hP).checks u).ready i j m) ↔
      (∀ j, (T.checks u).ready i j m) ∧ P i m := by
  constructor
  · intro h
    refine ⟨fun j => ?_, h (some none)⟩
    cases j with
    | none => exact h none
    | some j => exact h (some (some j))
  · rintro ⟨h, hp⟩ (_ | (_ | j))
    · exact h none
    · exact hp
    · exact h (some j)

end
end SectionConjecture.LogBound.Simultaneous
