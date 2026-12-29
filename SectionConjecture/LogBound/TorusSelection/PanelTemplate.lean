import SectionConjecture.LogBound.TorusSelection.ScheduleRadius
import SectionConjecture.LogBound.TateSeeds.TateVertical

/-!
# Scalar template bounds before issuing a panel

Trcal 104–125 and 194–232. The coefficient bound on the chosen frame
is per column. The radius test counts all columns of the input panel.
The route used at issue already has the jet count for both consumers.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration
open scoped Grid Alphabet UpperHalfPlane Classical

namespace Template

variable (t : Template) (a : ℕ)

/-- Enlarge only the radius allowance and the jet count before reservation.
The original marks, punctures, phases, and interior coordinates are retained. -/
def onPanel : Template where
  tour := { t.tour with C := max (max 1 firstJets) t.tour.C }
  stops := ⟨t.stops.long, t.stops.start, t.stops.arc, t.stops.mid, t.stops.loop⟩
  cusp := t.cusp
  aux := t.aux
  inside := t.inside
  step := t.step
  temp := t.temp
  frame := ((2 * a + 1 : ℕ) : ℝ) * t.frame
  weight := t.weight

theorem onPanel_jets : max 1 firstJets ≤ (t.onPanel a).tour.C :=
  le_max_left _ _

/-- The frame bound passed to the visit is still the per-column bound.
Only the radius charge is multiplied by the width of the panel. -/
theorem onPanel_used (b : TensorBand) (h : Fintype.card b.I.α = 2 * a + 1) :
    (t.onPanel a).Used (t.onPanel a).tour b t.temp t.frame t.weight := by
  refine ⟨rfl, le_of_eq ?_, le_rfl⟩
  change radius b.I t.temp.width t.frame =
    200 * t.temp.width * (((2 * a + 1 : ℕ) : ℝ) * t.frame)
  rw [radius, h]
  ring

end Template
end SectionConjecture.LogBound.SeedEstimates.CuspRoute
end
