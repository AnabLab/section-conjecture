import SectionConjecture.LogBound.CatalogueLevels.PostedOrder

/-!
# The marked pair at its original slot

Use the issued marking for both chart maps. Only the H slot uses
the arc family. Before posting the moving output, the pair and its
centre are independent of the choice of marking.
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

local instance paidSlotInterpolationSystem : InterpolationSystem := recovery.sky
local instance paidSlotGlobalRecentering : GlobalRecentering := GlobalRecentering.holds
local instance paidSlotOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance paidSlotArenaFacts : Arena.Facts := Arena.Facts.holds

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
open ProbeProducts Grid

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

open JointPlan.Centres Groups DigitWindows
open Transport Schanuel.Circuit ValuedLattice

local notation "addr₀" => entry i ν j g b₀
local notation "slot₀" => SlotData q width δ Bc P C A ι J H η M entry i ν j g b₀

private theorem charts_at {X Y : Type*} (p : Prop) [Decidable p]
    (f : X → Y → Type*) (x x' : X) (y y' : Y) :
    f (if p then x else x') (if p then y else y') =
      if p then f x y else f x' y' := by
  split <;> rfl

/-- Pack the charts obtained from `BandCharts.at_paid_root` at the prescribed
address. The full posted pair and the complete chart are retained, so
both maps use the same mark. -/
theorem SlotData.of_paid_charts :
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    ∀ (v : ArchSlice.Paired (Y.V i) (ι addr₀) (Y.V i).c.fuel.ink z
      (η i) J acc (q.σ i) H (M addr₀))
      (r₀ : AddAut v.moving.Y)
      (chart : BandCharts Y q W width P i (if j = .H then frame.arc else frame.common)
        (if j = .H then A i g else C i g) (v.post r₀) tol),
      ∃ t : slot₀, t.1 = v.post r₀ ∧ HEq t.2 chart := by
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  intro v r₀ chart
  have h := charts_at (j = .H) (fun w b => BandCharts Y q W width P i w b (v.post r₀) tol)
    frame.arc frame.common (A i g) (C i g)
  exact ⟨⟨v.post r₀, cast h chart⟩, rfl, cast_heq h chart⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
