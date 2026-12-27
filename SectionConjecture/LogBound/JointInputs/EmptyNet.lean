import SectionConjecture.LogBound.JointInputs.Signals

/-!
# The empty net of field tests

§23.8 and erratum A-1; the leaf chain of `CatalogueLevels/MeasuredLeaf.lean`. The trials of
`ComparisonsLeaf.test` may be the empty net: no retained checks and no field tests
(`Frame.Budget.Net.empty`). Then the leaks are paid on every sequence (`JointInputs.paid_empty`),
and eligibility is validity, the amplitude bound and success (`JointInputs.eligible_empty`), so
`PassLeaf` asks for the good leaves at those indices only.
-/

namespace SectionConjecture.LogBound.ScheduleFields

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec SurfaceMetric LimitStates Schanuel.MovingFlags
open Filter Topology
open scoped UpperHalfPlane
open Flags RetainedTests Variation

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}

open HodgeBounds HodgeBounds.Lift Amplitude
open Schanuel ShiftedLattice
local instance : Rebate := Rebate.holds

namespace Frame.Budget

variable {F : Frame r N} {b : F.Budget d} {a c : ℝ}

/-- The net with no checks and no field tests. -/
def Net.empty (h : b.Radii c) (a : ℝ) : Net h a where
  T := { valid := fun _ => True
         eligible := .of_forall fun _ => trivial
         I := fun _ => Empty
         ready := fun _ e _ => e.elim
         late := .of_forall fun _ e => e.elim }
  I := fun _ => Empty
  trial := fun _ _ e => e.elim

end Frame.Budget

end
end SectionConjecture.LogBound.ScheduleFields

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open Filter Topology Flags Construction JointPlan Realization
open OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open RetainedTests ScheduleFields Frame Frame.Budget

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

open HodgeBounds HodgeBounds.Lift Amplitude

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W} {p h N l : ℕ} [Fact p.Prime]
  {v : Design p band x h} {sel : ℕ → ℕ → ℕ → ℕ}
  {r : (v.plan.experiments sel).s.Schedule}
  {u : RegionData (Register.schedule r x) N l} {A : u.fields.E.calibration.Amplitudes}

/-- With the empty net, eligibility is the amplitude bound and success. -/
theorem eligible_empty {i m : ℕ} :
    Eligible (r := r) (Net.empty u.h u.a) A i m ↔
      useAt (r := r) A (Net.empty u.h u.a).T i m := by
  unfold Eligible useAt
  constructor
  · rintro ⟨hv, ha, hs, -⟩
    exact ⟨hv, ha, hs, fun e => e.elim⟩
  · rintro ⟨hv, ha, hs, -⟩
    refine ⟨hv, ha, hs, fun o => ?_⟩
    cases o with
    | none => exact fun _ e => e.elim
    | some e => exact e.elim

/-- With the empty net, the leaks are paid on every sequence. -/
theorem paid_empty (s : ℕ → ℕ) : Paid (r := r) (Net.empty u.h u.a) A s :=
  fun _ _ => .of_forall fun _ _ _ _ e => e.elim

end
end SectionConjecture.LogBound.JointInputs
