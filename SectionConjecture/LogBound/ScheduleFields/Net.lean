import SectionConjecture.LogBound.ScheduleFields.Radii
import SectionConjecture.LogBound.RetainedTests.Replicas

/-!
# Replica thresholds after the choice of amplitude

§23.8 and erratum A-1, step 3. The finite phase net
may vary after the common mode has been selected. The
realization estimates are required on one sequence of
experiments at fixed scale. Intersect all their thresholds
with those of the other tests at the same scale.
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

/-- A field test at an actual location. The fee for each
replica is already normalized by the degree of the cover. -/
structure Trial (b : F.Budget d) (a c D : ℝ) (i : ℕ) where
  loc : Location F d a c i
  values : Hole.Values (b.edge loc)
  J : ℕ → ℝ
  approximates : let x := values.field D (F.Z.K.height i)
    Tendsto (fun n => J n / 2 ^ n) atTop (𝓝 (x.modified / x.degree))

/-- One finite test list per valid scale. It may grow with
the scale. The mandatory tests include scalar and permutation
comparisons in addition to the moving energy bounds. -/
structure Net (h : b.Radii c) (a : ℝ) where
  T : RetainedTests.Checks F.Z.U
  I : ℕ → Type
  [finite : ∀ i, Finite (I i)]
  trial : ∀ i, T.valid i → I i → Trial b a c h.D i

attribute [local instance] RetainedTests.Checks.small Net.finite

namespace Net

variable {h : b.Radii c} (P : Net h a) (m : ℕ → ℕ)

/-- At this replica all field tests use the same mode. -/
def within (i n : ℕ) : Prop :=
  ∀ (hi : P.T.valid i) (j : P.I i), let y := P.trial i hi j
    b.checked h.D y.loc y.values (m i) n (y.J n)

/-- No bound on the number of phases or degree enters the
cost or the mode choice. They affect the threshold here. -/
theorem eventual (i : ℕ) : ∀ᶠ n in atTop, P.within m i n := by
  by_cases hi : P.T.valid i
  · have h₀ : ∀ᶠ n in atTop, ∀ j : P.I i, let y := P.trial i hi j
        b.checked h.D y.loc y.values (m i) n (y.J n) := by
      refine eventually_all.mpr fun j => ?_
      exact ready (F.one i) (by unfold dyadic; positivity) (P.trial i hi j).approximates
    exact h₀.mono fun _ h' _ => h'
  · exact .of_forall fun _ h' => (hi h').elim

/-- Intersection with the other replica tests, including
the case in which some finite lists are empty. -/
def checks : RetainedTests.Checks F.Z.U where
  valid := P.T.valid
  eligible := P.T.eligible
  I i := Option (P.T.I i)
  ready i j n := match j with
    | some z => P.T.ready i z n
    | none => P.within m i n
  late := by
    filter_upwards [P.T.late] with i hi j
    cases j with
    | none => exact P.eventual m i
    | some z => exact hi z

end Net
end Frame.Budget

end
end SectionConjecture.LogBound.ScheduleFields
