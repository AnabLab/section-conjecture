import SectionConjecture.LogBound.TateSeeds.TateSeat

/-!
# One scalar clearance for all the selected templates

Trcal 194–232. The pitch is priced separately. The fixed endpoints,
interior sections, punctures and frame radii are read before the
embedding or the replica is chosen.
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


/-- The algebraic noncollisions of one scalar chart. The two positions
at the cusp move with the pitch and need no fixed distance from it. -/
structure Template where
  tour : CuspRoute Unit
  stops : tour.Stops
  cusp : tour.S.c ∈ tour.S.C.holes
  aux : ∀ i ∈ tour.S.C.holes, tour.M.q i - tour.M.q tour.S.c ≠ 1
  inside : ∀ j, j ≠ 0 → j ≠ Fin.last tour.r.n → ∀ i ∈ tour.S.C.holes,
    tour.M.q (tour.r.centre j) ≠ tour.M.q i
  step : ∀ j : Fin tour.r.n, j.castSucc ≠ 0 → j.succ ≠ Fin.last tour.r.n →
    tour.M.q (tour.r.centre j.castSucc) ≠ tour.M.q (tour.r.centre j.succ)
  temp : Therm
  frame : ℝ
  weight : ℕ

/-- The two tests on D in `calibrated_stops` which precede the choice
of the pitch and the number of jets. -/
def Template.Covered (t : Template) (δ R : ℝ) : Prop :=
  (∀ σ : qbar →+* ℂ, t.tour.Separated σ δ R) ∧
  200 * t.temp.width * t.frame ≤ R

/-- The source is fixed before the packet. The issue may change all
labels by `CuspRoute.labels`. Its actual thermal radius and its grid
weight must still fit the reservation for this source. Each stationary
column has one coordinate, so its width factor is one. -/
def Template.Used (t : Template) (v : CuspRoute Unit) (b : TensorBand)
    (temp : Therm) (M : ℝ) (weight : ℕ) : Prop :=
  t.tour = v ∧ radius b.I temp.width M ≤ 200 * t.temp.width * t.frame ∧
    weight ≤ t.weight

/-- The phase and the new marked labels do not enter these estimates. -/
theorem Template.at_issue {t : Template} {v : CuspRoute Unit} {b : TensorBand}
    {temp : Therm} {M δ R : ℝ} {weight : ℕ} (h : t.Covered δ R)
    (use : t.Used v b temp M weight) :
    v.Stops ∧ (∀ σ : qbar →+* ℂ, v.Separated σ δ R) ∧ radius b.I temp.width M ≤ R := by
  obtain ⟨rfl, hu, -⟩ := use
  exact ⟨t.stops, h.1, hu.trans h.2⟩

/-- Fix the whole list before the embeddings. The conjugates of each
algebraic coordinate form a finite set. Bound their norms and the frame
radii above, and take a positive lower bound on the nonzero distances
in `Separated`, including the auxiliary coordinate one unit from the
cusp. Equal coordinates in the gap clause use the equality alternative.
The family of genuine interior steps may be empty. -/
theorem schedule_radius {I : Type} [Finite I] (t : I → Template) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ i, (t i).Covered δ R := by
  sorry

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
end
