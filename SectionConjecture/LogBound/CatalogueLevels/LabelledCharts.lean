import SectionConjecture.LogBound.CatalogueLevels.ReferenceCharts
import SectionConjecture.LogBound.JointPlan.Centres.LabelledProducts

/-!
# Ordinary representatives and charts for the issued menu

Trcal 114–189. Install the five charts in the ordinary family, before
choosing the cast. Both products, the full population, the prices and
the placements of the issued blocks remain unchanged.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts JointPlan Realization PassiveWindows ProductDisks
open Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

namespace CatalogueLevels.PhysicalLayer
open SAV AV SmallDivision Counterexample.Coordinates.Prepared PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {u} {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ N l₀ : ℕ}
  {y : PhysicalLayer u N l₀}
  {σ : ℕ → ℝ} {frame : JointPlan.Frame S (2 * f.π.a) d}
  {L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g width r.window.lambda₀ σ t₀}

open ProbeReadings.FixedCharts MeasuredFlags

variable (L) (i : ℕ)

local notation "chosenSchedule" => Register.schedule u r.round
local notation "diag" => frame.commonDiagram id width r.window.lambda₀

/-- Compute the five presentations at the original label on both
registers. No reference chart is chosen from a proof of depth. -/
def labelCharts : ReferenceCharts L.fromLabels i where
  F := ⟨atLabel (Steps.F (diag)) ((chosenSchedule).scale i),
    atLabel_depth _ _, rfl⟩
  E := ⟨atLabel (Steps.E (diag).r) ((chosenSchedule).scale i),
    atLabel_depth _ _, rfl⟩
  graph := ⟨atLabel (Steps.graph (diag).r) ((chosenSchedule).scale i),
    atLabel_depth _ _, rfl⟩
  V ν := ⟨atLabel (Steps.V (diag) ν) ((chosenSchedule).scale i),
    atLabel_depth _ _, rfl⟩
  H := ⟨atLabel (Steps.H (frame.wires id width r.window.lambda₀).a) ((chosenSchedule).scale i),
    atLabel_depth _ _, rfl⟩

variable {L}

/-- Set the raw charts before measuring distances, while retaining the
original cap and the full sample of paired products. -/
theorem OrdinaryData.fromLabels (h : OrdinaryData L δ Bc) :
    OrdinaryData L.fromLabels δ Bc :=
  ⟨h.small, h.budget, h.displays, L.fromLabels_products h.products, L.fromLabels_ordinary,
    L.fromLabels_speed r.window.positive (Register.square u r.round) h.displays.fits⟩

/-- At the stage of planting, changing the reference charts uses the
very same installed data. This happens before preparing the cast. -/
def JointReading.fromLabels {n e} (w : JointReading L δ Bc n e) :
    JointReading L.fromLabels δ Bc n e :=
  ⟨w.conditions.fromLabels, w.domain, w.large, w.planted⟩

variable (frame y σ width t₀) {P : ℕ}
    (hP : P + 1 ≤ N) (hr : frame.Ranged P y.L)

local notation "L₀" =>
  frame.labelled y.g σ (Register.square u r.round) hP hr width r.window.lambda₀ t₀

/-- The preassigned cap for the two displayed products and the
original reference charts, at the radius of the issued band. -/
theorem Displays.labelled (h : y.Displays frame width σ) (hd : 0 < δ)
    (hb : JointPlan.Frame.sourceCap S width r.window.lambda₀ t₀ ≤ Bc) :
    OrdinaryData L₀ δ Bc :=
  ⟨hd, hb, h, frame.labelled_caps y.g σ (Register.square u r.round) hP hr width
     r.window.lambda₀ t₀, (L₀).fromLabels_ordinary,
    (L₀).fromLabels_speed r.window.positive (Register.square u r.round) h.fits⟩

/-- Use the same five charts at the prescribed radius as in the
construction of both displayed products. -/
def displayedCharts : ReferenceCharts L₀ i :=
  labelCharts L₀ i

end CatalogueLevels.PhysicalLayer
end SectionConjecture.LogBound
end
