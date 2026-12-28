import SectionConjecture.LogBound.SeedEstimates.ScalarBills
import SectionConjecture.LogBound.SeedEstimates.WireRates

/-!
# Scalar demands from the reserved invoices

Trchoice 6–28 and 89–104. Number the formats once, before the
selected layer. Use that numbering again with the actual depths
when imposing all the scalar tests on the retained pair.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds TorusLevels
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds


open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude
open CalibratedSides JointInputs ChosenModes

/-- One numbering independent of speeds, seats and relative weights. -/
def ScalarFormats.index (s : ScalarFormats) : s.Z ↪ ℕ :=
  let f := Countable.exists_injective_nat s.Z
  ⟨f.choose, f.choose_spec⟩

namespace TourFormats.ScalarBills

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (p : ScalarBills R s)
    (len : s.Z → ℕ) (depth : s.Z → ℝ) (M : s.Z → ℕ)

/-- Use the original seat budget at its own temperature. -/
def cost (z : s.Z) : WireCost :=
  (p.bill z).wireCost (T := s.temp z) le_rfl (len z) (depth z) (M z)

/-- The test list for `ChosenModes.impose`. The default also covers an
empty set of scalar formats. -/
def demands : ℕ → Demand :=
  Function.extend s.index (fun z => (p.cost len depth M z).demand)
    (fun _ => ⟨GridInputs.cap, 0, 0, 0⟩)

theorem at_index (z : s.Z) :
    (p.cost len depth M z).demand = p.demands len depth M (s.index z) :=
  (s.index.injective.extend_apply (fun z => (p.cost len depth M z).demand)
    (fun _ => ⟨GridInputs.cap, 0, 0, 0⟩) z).symm

/-- Apply the scalar tests of `ReservedExperiment` to the same
amplitude as the field and energy tests, before any subsequence. -/
theorem paid {w : Survey} {r : w.Schedule} {N d₀ : ℕ} (P : RegionData r N d₀)
    (A : P.fields.E.calibration.Amplitudes)
    (hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := r) (impose P (p.demands len depth M)).fields.ok i (A.m i)) :
    ∃ δ₀ : s.Z → ℝ, (∀ z, 0 < δ₀ z) ∧
      ∀ᶠ i in P.fields.L.toFilter, ∀ z,
        (p.cost len depth M z).Paid (P.q.Z.fuel i) (dyadic (A.m i)) (δ₀ z) :=
  WireCost.outer P _ _ s.index (p.at_index len depth M) A hu

end TourFormats.ScalarBills
end
end SectionConjecture.LogBound.SeedEstimates
