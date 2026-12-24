import SectionConjecture.LogBound.CalibratedSides.Selection
import SectionConjecture.LogBound.JointInputs.Fields

/-!
# Calibration along the field tests of the marked grid

Section 23.8 and [M, K.3.6]. Keep all energy and leakage tests
when adding the scalar rates for a countable collection of
prescribed comparisons.
-/

namespace SectionConjecture.LogBound.ChosenModes

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec
open HodgeBounds HodgeBounds.ShearCalibration HodgeBounds.AnnularComparison
open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude
open JointInputs CalibratedSides

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {w : Survey} {r : w.Schedule} {N d : ℕ}
  (P : RegionData r N d) (p : ℕ → Demand)

/-- Extract one vanishing rate for each of the countably
many requests. No dependence on the accuracy or amplitude. -/
def rates (j : ℕ) : Toll (p j) := (supply (p j)).some

/-- Add the scalar requirements before measuring the energy.
All locations, radii, field values and the activated grid are
unchanged. -/
def impose : RegionData r N d :=
  { P with tests := CalibratedSides.append (rates p) P.tests }

variable {g : Calibration r} {A : g.Amplitudes} {keep : ℕ → ℕ → Prop} {s : ℕ → ℕ}

/-- The original requirements still hold through the chosen
mode, including the uniform energy bound. -/
theorem forget {i m : ℕ} (h : Calibration.Usable (r := r) (impose P p).fields.ok i m) :
    Calibration.Usable (r := r) P.fields.ok i m :=
  ⟨fun n hn => ⟨(h.1 n hn).1.1, (h.1 n hn).2⟩, h.2⟩

/-- Discarding only the extra scalar requests does not
require any further thinning. -/
theorem sequence (h : Sequence A (impose P p).fields.ok keep s) :
    Sequence A P.fields.ok keep s :=
  ⟨h.mono, h.ready, fun i => forget P p (h.scalar i), h.retained⟩

/-- Each fixed comparison can now ask for an arbitrarily
small error, after fixing the mode. The threshold is independent
of the retained subsequence index. -/
def Balanced (A : g.Amplitudes) (s : ℕ → ℕ) : Prop :=
  ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ᶠ i in atTop,
    Balance (P.q.Z.fuel (s i)) (p j).T (p j).L (p j).D (p j).R ε δ
      (dyadic (A.m (s i)))

/-- The scalar rates are enough on every retained sequence
for the original field choices. -/
theorem balanced (h : Sequence A (impose P p).fields.ok keep s) :
    Balanced P p A s := by
  have hs : Sequence A (impose P p).tests.ok keep s :=
    ⟨h.mono, h.ready, fun i =>
      ⟨fun n hn => ((h.scalar i).1 n hn).1, (h.scalar i).2⟩, h.retained⟩
  exact fun j _ he => apply_rate (v := rates p) (q := P.tests) hs j he

end
end SectionConjecture.LogBound.ChosenModes
