import SectionConjecture.LogBound.SeedEstimates.MarkedScalar
import SectionConjecture.LogBound.SeedEstimates.IssuedTop
import SectionConjecture.LogBound.TorusSelection.ScalarMeasured

/-!
# The actual booked realization of an issued scalar quotient

Each long label has a single marked model. Every slot bearing that
label, including a second use of the shared input, reads its own route
on the same marked block. The names and their order are fixed at issue.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ScalarColumns

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Modularity.Pat
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan M5
open TorusSelection.Coverage TorusSelection.Coverage.ScheduleTemplates
open ShearCalibration SurfaceMetric PeriodCalibration Filter
open MarkedCharts VolumeComparison Puiseux MovingGates MovingGates.Vertical
open BoundaryCosts.Physical
open scoped Grid Alphabet UpperHalfPlane

variable {k η J ε : ℝ} {Z : Systems} {power : Long Z → ℕ}
    {L : Region} {v : Program k η J ε} {T : ScheduleTemplates}
    (stops : T.Sources v) (c : stops.Support)

/-- At the issuing embedding the radial lift from the auxiliary
marking evaluates the original zero branch. No phase or later
measurement enters this comparison. -/
def OnRay {U : Type} [TopologicalSpace U] {P : MarkedLines U} {t : U}
    (s : HyperbolicMarking P t) (w : CuspRoute Unit) {b : TensorBand}
    (m : MarkedLine w.M s.p b) (σ : qbar →+* ℂ) (Q : Pool) : Prop :=
  ∀ᶠ H : ℝ in atTop,
    let angles := Q.tint (fun _ => H) (pair 1 1) ∘ cuspSlot
    ∃ (wet : ∀ j f, Absolute σ angles (w.fibre j f)) (x : ℍ)
      (ray : Path s.start x),
      (∀ u, (s.p (ray u)).val = σ (w.M.q w.S.c) + Real.exp (-H * u.val)) ∧
      m.β x = evalMarkings σ angles wet 0

/-- Identify both the continuous chart and the arithmetic action of the
particular booked wire. At issue, label the full panel in
the same coordinates as the continued auxiliary basis. -/
def OnSource (z : v.B × Fin v.N) {a : ℕ} {K : Region} {r : BandRow a K L}
    (model : MarkedScalar r) : Prop :=
  let b := band v.ι v.p z
  letI : DecidableEq b.n := b.I.dec
  letI : Fintype b.n := b.I.fin
  let w := (stops.source z).route
  let h := c z
  HEq h.P model.P ∧ HEq h.block model.block ∧ HEq h.chart model.chart ∧
  HEq h.name model.names ∧ model.cusp = v.σ (w.M.q w.S.c) ∧
  ∃ (t : h.T) (s : HyperbolicMarking h.P t) (m : MarkedLine w.M s.p b),
    HEq t model.t ∧ HEq s model.s ∧ t ∈ h.fibres ∧
    m.base = v.σ.comp w.M.q ∧ m.C = w.C ∧
    m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon h.block) ∧
    (stops.source z).rows.main = m.action ∧ OnRay s w m v.σ v.P

/-- The same finite instructions are used on repeated bins, including
the initial root and the row of each auxiliary column. -/
def SharedInstructions : Prop :=
  ∀ i j j', v.p.bin (i, j) = v.p.bin (i, j') →
    (stops.source (i, j)).route = (stops.source (i, j')).route ∧
    HEq (stops.source (i, j)).rows (stops.source (i, j')).rows

/-- Both bank tests specialize this predicate to their own original
booking. Each row is reduced in the input coordinates of this very
program and every bin on this label uses its prescribed support. -/
def Realized (top : IssuedTop Z power L v) : Prop :=
  Ready k v.m v.p ∧ SharedInstructions stops ∧
  ∃ family : ∀ i, MarkedScalar (top.rows i),
    ∀ z : v.B × Fin v.N, OnSource stops c z
      (family (repeated (Z := Z) id (cast top.labels z.1)))

/-- Give the natural quotient of index a the display marker m.
The shift has the preimage sign, as on the moving register. -/
def WithMarkers (m : Long Z → ℝ) (top : IssuedTop Z power L v) : Prop :=
  Realized stops c top ∧
    ∀ i, top.shift i = -Digit.index ((m i - power i) * Real.log k)


end SectionConjecture.LogBound.SeedEstimates.ScalarColumns
end
