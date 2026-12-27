import SectionConjecture.LogBound.TorusLevels.IssuePrices
import SectionConjecture.LogBound.TorusLevels.StageDepth
import SectionConjecture.LogBound.CatalogueLevels.FullReadings

/-!
# Reserve the physical regime at the source cap

Trwindow 34–49 and 162–207. The full-source book and the grid
use the same strip, depth and accuracy before the sequence of packets.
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

namespace TourFormats

/-- The same reservation used by DirectSetup supports the stage
geometry at the full source cap. The requested cusp depth can depend on the chosen
span. The number of marks, later speeds, and the selected filter do not enter. -/
theorem reserve_source (v : TourFormats) (S : MarkedWires.Shape) (width : ℝ)
    (b : Scales.Band) (t₀ h d : ℕ) {δ : ℝ} (hδ : 0 < δ) (L : ℝ)
    (length : ℕ → ℝ → ℝ) (inner : ℕ → ℝ → ℝ → ℝ) :
  let Bc := JointPlan.Frame.sourceCap S width b.lambda₀ t₀
  let hB : 0 ≤ Bc := JointPlan.Frame.sourceCap_nonneg
  let α := Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2) (5 * Request.count h d)
  JointPlan.Frame.distanceCap S width b.lambda₀ t₀ ≤ Bc ∧ 0 < α ∧
  ∃ c : ℕ, 1 ≤ c ∧ PhysicalPrograms.GridDepth c ∧
    ∃ q : v.Reservation h d b hδ hB L,
      length q.count q.J ≤ q.span ∧
      inner q.count q.J q.span ≤ q.cusp ∧ ((c + 3 : ℕ) : ℝ) ≤ q.cusp ∧
      let w := q.regime
      Lengths.span ((q.count : ℝ) * q.count) (1 / 2) q.J (α / 4) ≤ w.L ∧
      w.ε = α / 2 ∧ 1 - b.δ / 2 ≤ w.βmax ∧ 0 < w.lo ∧ 0 < w.hi ∧
      ∀ᶠ k : ℝ in atTop, (∀ β ≤ w.βmax, Nonempty (WindowCalendar w k β)) ∧
        (∀ β ≤ w.βmax, k ^ β ≤ w.C * k) ∧
        ∀ β ≤ w.βmax, ∀ x : ℂ, ‖x‖ ≤ Real.exp (-w.C * k) → x ∈ specDom (k ^ β) := by
  intro Bc hB α
  have ha : 0 < α :=
    Book.accuracy_pos (div_pos (div_pos (allowance_pos (div_pos hδ (by norm_num)) hB)
      (by norm_num)) (by norm_num)) (Book.groups_pos h d)
  obtain ⟨c, hc, geo⟩ := PhysicalPrograms.stage_geometry
  obtain ⟨q, hq, depth⟩ := v.reserve h d b hδ hB L length (fun _ _ => ((c + 3 : ℕ) : ℝ))
  let C := max q.cusp (inner q.count q.J q.span)
  have hl : q.cusp ≤ C := le_max_left _ _
  let r : v.Reservation h d b hδ hB L :=
    { q with cusp := C, hc := q.hc.trans_le hl, room := q.room }
  refine ⟨JointPlan.Frame.distanceCap_le_sourceCap, ha, c, hc, geo,
    r, hq, le_max_right _ _, depth.trans hl, ?_⟩
  intro w
  have hw := w.thresholds.choose_spec.choose_spec
  have wide := r.room
  rw [show GridInputs.cap.width = (1 : ℝ) / 2 from Grid.rig_width] at wide
  exact ⟨wide, rfl, PhysicalPrograms.exponents b h d hδ hB r.hl r.hc, hw.1, hw.2.1,
    (WindowCalendar.eventually w).and ((orderedDepths w).and (eventually_inner w))⟩

end TourFormats
end
end SectionConjecture.LogBound.SeedEstimates
