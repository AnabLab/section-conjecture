import SectionConjecture.LogBound.CatalogueLevels.SlotOrder
import SectionConjecture.LogBound.PriceChange.FinitePairs

/-!
# Read the selected chart in the ordered array

Trcal 349–366. The common and arc links have different domains.
In each case use the restriction maps of the same ordinary chart
at every lift and marking.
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
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full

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

open PriceChange

namespace FiveRays

variable {A₁ : Arena} {X₀ Y₀ : Type} [PeriodBounds.Alphabet X₀] [AddCommGroup X₀]
    [PeriodBounds.Alphabet Y₀] [AddCommGroup Y₀] {h₀ d₀ s₁ time : ℕ}
    {F E graph : A₁ X₀} {val : Request h₀ d₀ → A₁ X₀} {arc : A₁ Y₀}

/-- The prescribed reference of a common test together with its depth
and the ray identity used to install its digits. -/
def common (p : FiveRays (s₁ + 2) (s₁ + 4) time F E graph val arc)
    (ν : Request h₀ d₀) (j : Test) (hj : j ≠ .H) :
    Σ x : A₁ X₀, Link.Presentation (PairPlan.rayDepth s₁ j) time x :=
  match j, hj with
  | .F, _ => ⟨F, p.F⟩
  | .E, _ => ⟨E, p.E⟩
  | .graph, _ => ⟨graph, p.graph⟩
  | .V, _ => ⟨val ν, p.V ν⟩
  | .H, bad => (bad rfl).elim

end FiveRays

set_option maxHeartbeats 400000 in
/-- Identify the prescribed reference at each common address and the
depth-one chart on the arc. -/
def SlotData.IssuedOrder : Prop :=
  ∀ {Z : Type} {F₀ : Z → Type} [∀ j, Fintype (F₀ j)]
  {ι : ∀ j, F₀ j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z}
  (rays : ReferenceCharts L i)
  (h : OrdinaryData L δ Bc) (hs : seedDomain (u := u) i)
  (he : NearSplit q L P C A δ Bc i) (ν : Request (2 * f.π.a) d) (g : frame.Γ i),
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    (∀ j (b : Fin (n i ν (decide (j = .H))))
        (v : SlotData q width δ Bc P C A ι J H η M entry i ν j g b) (hj : j ≠ .H),
      let l : Link (v.1.seed h.seed_accuracy hs) (L.common i g) tol := by
        have ev := (v.link h hs he).2
        dsimp only at ev
        rw [ite_eq_right hj] at ev
        exact ev
      let ch := (rays.common ν j hj).2.chart
      v.orderedExpr rays = .perm l.e.toEquiv (ch.expr J (t₀ * ScaleCap.width))) ∧
    ∀ (b : Fin (n i ν true))
        (v : SlotData q width δ Bc P C A ι J H η M entry i ν .H g b),
      let l : Link (v.1.seed h.seed_accuracy hs) (L.arc i g) tol := (v.link h hs he).2
      v.orderedExpr rays = .perm l.e.toEquiv (rays.H.chart.expr J (t₀ * ScaleCap.width))

set_option maxHeartbeats 400000 in
/-- Use the indicated link at all marks with one table of reference charts. -/
theorem SlotData.issued_order :
    SlotData.IssuedOrder (L := L) (q := q) (P := P) (δ := δ) (Bc := Bc)
      (C := C) (A := A) (i := i) := by
  intro Z F₀ hF ι hι J H η M n entry rays h hs he ν g
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  constructor
  · intro j b v hj
    cases j <;> first | rfl | exact (hj rfl).elim
  · exact fun _ _ => rfl

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
