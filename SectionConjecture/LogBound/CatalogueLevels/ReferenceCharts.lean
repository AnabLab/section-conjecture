import SectionConjecture.LogBound.BoundaryCosts.PrescribedRay
import SectionConjecture.LogBound.CatalogueLevels.FullReference

/-!
# The five prescribed references at the original linked slots

Trcal 153–189 and trsync 100–164. Install one family of restriction
charts before choosing a cast or replicas. Keep the actual register
changes from the links, the original scalar endpoints and the full
readings on the lift fibre.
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

variable {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {e : ℕ → Request (2 * f.π.a) d → Test → ℝ}
  (w : JointReading L δ Bc n e) (i : ℕ) (hi : i ∈ w.domain)

/-- Present all reference rays in their respective registers. The family
of charts is independent of the lifts. -/
structure FiveRays {A : Arena} {X Y : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
    [PeriodBounds.Alphabet Y] [AddCommGroup Y] {h d : ℕ} (nF nV t : ℕ)
    (f e g : A X) (v : Request h d → A X) (a : A Y) where
  F : Link.Presentation nF t f
  E : Link.Presentation 1 t e
  graph : Link.Presentation 1 t g
  V : ∀ ν, Link.Presentation nV t (v ν)
  H : Link.Presentation 1 t a

variable (L) in
/-- One family of charts per retained index. Only the V ray depends
on the request. No ray depends on a lift, marking, replica or phase. -/
abbrev ReferenceCharts :=
  FiveRays (referenceDepth S width r.window.lambda₀ .F)
    (referenceDepth S width r.window.lambda₀ .V) t₀
    (L.rayF i) (L.rayE i) (L.rayGraph i) (L.rayV i) (L.rayH i)

/-- Simultaneous realizability of all five reference rays. -/
def HasReferenceCharts (L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g
    width r.window.lambda₀ σ t₀) (i : ℕ) : Prop :=
  Nonempty (ReferenceCharts L i)

namespace JointReading

include w in
/-- One simultaneous family is always available. Issued tests can also
use any other prescribed family realizing the same ordinary rays. -/
theorem reference_charts : HasReferenceCharts L i := by
  unfold HasReferenceCharts
  have rays := w.conditions.ordinary i
  obtain ⟨⟨F, hF, hF'⟩, ⟨E, hE, hE'⟩, ⟨G, hG, hG'⟩, V, ⟨H, hH, hH'⟩⟩ := rays
  choose v hv hv' using V
  exact ⟨⟨⟨F, hF, hF'⟩, ⟨E, hE, hE'⟩, ⟨G, hG, hG'⟩, fun ν => ⟨v ν, hv ν, hv' ν⟩,
    ⟨H, hH, hH'⟩⟩⟩

variable (rays : ReferenceCharts L i)

set_option maxHeartbeats 400000 in
/-- The five tests for the selected-cast step. Each expression uses
its prescribed restriction maps and the permutation and endpoint of
this particular link. The source reading remains the full probe. -/
def issuedTests (ν : Request (2 * f.π.a) d) (j : Test) (g : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) :
    letI := (y.V i).c.fuel.regular
    letI := (y.V i).laws
    {t : Physical.CentreTest ((w.planted i hi).1.seed ν j g b)
        (allowance (δ / 100) Bc) (L.fullProbe i ν j g) //
      t.y = (w.readings i hi).target ν j g b} := by
  let := (y.V i).c.fuel.regular
  let := (y.V i).laws
  let l := ((w.planted i hi).2 ν j g b).1
  cases j with
  | H => exact Link.onRay l rays.H
  | F => exact Link.onRay l rays.F
  | E => exact Link.onRay l rays.E
  | graph => exact Link.onRay l rays.graph
  | V => exact Link.onRay l (rays.V ν)

set_option maxHeartbeats 400000 in
/-- The entire family of tests realizes the prescribed price forms. -/
def IssuedForms : Prop :=
  ∀ (ν : Request (2 * f.π.a) d) (j : Test) (g : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))),
    letI := (y.V i).c.fuel.regular
    letI := (y.V i).laws
    rayForm (w.issuedTests i hi rays ν j g b).val =
      referenceForm S width r.window.lambda₀ t₀ ((w.planted i hi).1.seed ν j g b).J j

set_option maxHeartbeats 400000 in
/-- The forms used for the common price cap apply to these particular
tests on the full population. -/
theorem issuedTests_form : IssuedForms w i hi rays := by
  intro ν j g b
  let := (y.V i).c.fuel.regular
  let := (y.V i).laws
  let l := ((w.planted i hi).2 ν j g b).1
  cases j with
  | H => exact Link.onRay_form l rays.H
  | F => exact Link.onRay_form l rays.F
  | E => exact Link.onRay_form l rays.E
  | graph => exact Link.onRay_form l rays.graph
  | V => exact Link.onRay_form l (rays.V ν)

end JointReading
end CatalogueLevels.PhysicalLayer
end SectionConjecture.LogBound
end
