import SectionConjecture.LogBound.SeedEstimates.ScalarDemands
import SectionConjecture.LogBound.SeedEstimates.AllGrades

/-!
# The scalar tests on the reserved grid

Trcal 87–102 and 114–189. On the same line as the moving sample
take the defect and bank estimates before choosing the occurrence,
its grades, its plan and the phase. The tolerance is uniform in all
of these choices.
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



namespace TourFormats.ScalarBills

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (p : ScalarBills R s)
    (len : s.Z → ℕ) (depth : s.Z → ℝ) (M : s.Z → ℕ)

variable {α : Type} {k : α → ℝ} {a : ∀ i, ThermalData (k i)}
    {U : Ultrafilter α} {grows : Tendsto k U atTop}
    {N : ℕ} {W : Square (sequence a grows).B GridInputs.cap}
    [∀ z j, DecidableEq (s.ι z j)] [∀ z j, Fintype (s.ι z j)]

/-- The scalar position in the quote fixes both the defect allowance
and the wire tolerance. The event includes every use of a format. -/
theorem scalar_grid (grid : GridBounds (sequence a grows).K N W) :
    ∃ ρ : s.Z → ℝ, (∀ z, 0 < ρ z) ∧
      (∀ z, let H := wireBound (s.ι z) R.count R.J
        GridInputs.cap.width * (2 * H + GridInputs.cap.width) * (2 * √H * ρ z) ≤
          ((p.cost len depth M z).e / 2) ^ 2) ∧
      ∀ᶠ i in U, ∀ z,
        let g := Vec.line W i 0
        AllGrades (s.ι z) (a := a i) g N (p.bill z).η ∧
        ∀ {C : s.B z → ℕ → Type} (plan : Plan C R.count) j,
          bank (band (s.ι z) plan j) g R.J ≤
            (p.cost len depth M z).e / 5 * √(Real.log (k i)) := by
  choose ρ hρ small using fun z =>
    distance_rate GridInputs.cap (wireBound (s.ι z) R.count R.J) (p.cost len depth M z).positive
  refine ⟨ρ, hρ, small, eventually_all.mpr fun z => ?_⟩
  filter_upwards [all_grades (s.ι z) grid (p.bill z).ηpos,
    marker_bank (s.ι z) grid (p.cost len depth M z).positive R.J] with i good raw
  exact ⟨good, fun plan j => raw plan j _ rfl⟩

end TourFormats.ScalarBills
end
end SectionConjecture.LogBound.SeedEstimates
