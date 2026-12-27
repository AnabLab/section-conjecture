import SectionConjecture.LogBound.CatalogueLevels.SlotLinks
import SectionConjecture.LogBound.CatalogueLevels.ReferenceCharts

/-!
# The reference expression at the selected band orders

Trcal 114–189. The link charge on the full product carries the two
supplied charts, at the same lift and marking as the moving sample.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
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

open Schanuel HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice
open Construction BoundaryCosts PriceBounds SeedEstimates SeedEstimates.ArchSlice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {N l₀ : ℕ} {Y : PhysicalLayer u N l₀}
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
variable {W : MarkedWires.Systems} {width δ Bc : ℝ} {t₀ : ℕ}
  {frame : JointPlan.Frame W.shape (2 * f.π.a) d}
  (L : frame.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
    width r.window.lambda₀ (fun i => (q.σ i : ℝ)) t₀)

local notation "tol" => allowance (δ / 100) Bc
open ProbeProducts Grid SurfaceEnergy.JetCost

variable {P : ℕ} {C A : ∀ i, frame.Γ i → LongBlocks W} {L q}
open ActiveRegister
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {i : ℕ}

local notation "input₀" => ThermalSamples.input u Y.V Y.free
local notation "sch₀" => Register.schedule u r.round
local notation "acc" => Book.accuracy (tol / 4 / 2) (5 * Request.count (2 * f.π.a) d)

variable {Z : Type} {F₀ : Z → Type} [∀ j, Fintype (F₀ j)]
  {ι : ∀ j, F₀ j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  (entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z)

variable {entry} {ν : Request (2 * f.π.a) d} {j : Test} {g : frame.Γ i}
  {b₀ : Fin (n i ν (decide (j = .H)))}

variable (rays : ReferenceCharts L i)

set_option maxHeartbeats 400000 in
/-- Apply the two prescribed chart changes to the reference expression.
The depth shift and the marking both come from this original pair. -/
def SlotData.orderedExpr (v : SlotData q width δ Bc P C A ι J H η M entry i ν j g b₀) :
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    SeedExpr (v.1.moving.Y × v.1.scalar.Y) := by
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  let levels := (W.shape.format width).levels r.window.lambda₀
  have ev := v.2
  by_cases hj : j = .H
  · rw [ite_eq_left hj] at ev
    let e := (activeEquiv W (frame.arc.labels levels (sch₀).scale) i).trans
      (ev.val.1.prodCongr ev.val.2)
    exact .perm e.toEquiv (rays.H.chart.expr J (t₀ * ScaleCap.width))
  · rw [ite_eq_right hj] at ev
    let e := (activeEquiv W (frame.common.labels levels (sch₀).scale) i).trans
      (ev.val.1.prodCongr ev.val.2)
    let ch := match j, hj with
      | .F, _ => rays.F.chart
      | .E, _ => rays.E.chart
      | .V, _ => (rays.V ν).chart
      | .graph, _ => rays.graph.chart
      | .H, bad => (bad rfl).elim
    exact .perm e.toEquiv (ch.expr J (t₀ * ScaleCap.width))

private theorem same_eval {α : Type*} {β : α → Type*} {x y : α} (eq : x = y)
    (f : ∀ z, β z) : HEq (f x) (f y) := by
  cases eq
  rfl

variable (h : OrdinaryData L δ Bc) (hs : seedDomain (u := u) i)
  (he : NearSplit q L P C A δ Bc i)
  (w : JointReading L δ Bc n (fun l _ _ => q.σ l)) (hi : i ∈ w.domain)
  (V : ∀ ν j g b, SlotData q width δ Bc P C A ι J H η M entry i ν j g b)

set_option maxHeartbeats 400000 in
/-- The expression of every selected test in the two original band orders. -/
def JointReading.OrderedExpressions : Prop :=
  ∀ (_same : w.planted i hi = movingPlant (h := h) (hs := hs) (entry := entry)
      (fun ν j g b => (V ν j g b).link h hs he)),
    ∀ (ν : Request (2 * f.π.a) d) (j : Test) (g : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))),
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    HEq (w.issuedTests i hi rays ν j g b).val.expr ((V ν j g b).orderedExpr rays)

set_option maxHeartbeats 400000 in
/-- For each issued test the expression in the chosen plant uses exactly
the two band changes of the original slot, with no change of reference. -/
theorem JointReading.issued_at_slot : w.OrderedExpressions rays h hs he hi V := by
  intro same ν j g b
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  cases j with
  | F => exact same_eval same (fun p => (Link.onRay (p.2 ν .F g b).1 rays.F).val.expr)
  | E => exact same_eval same (fun p => (Link.onRay (p.2 ν .E g b).1 rays.E).val.expr)
  | V => exact same_eval same (fun p => (Link.onRay (p.2 ν .V g b).1 (rays.V ν)).val.expr)
  | graph => exact same_eval same (fun p => (Link.onRay (p.2 ν .graph g b).1 rays.graph).val.expr)
  | H => exact same_eval same (fun p => (Link.onRay (p.2 ν .H g b).1 rays.H).val.expr)

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
