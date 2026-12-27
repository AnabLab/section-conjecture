import SectionConjecture.LogBound.CatalogueLevels.SlotLinks

/-!
# The scalar endpoint and the chart maps of the issued reading

Trmark 7–31 and trcal 114–189. The active table before the diagonal
restriction contains a duplicate, the equations and two copies of
the shared columns. Recover the nominated endpoint on this table
at every marked position of the installed array.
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
open ProbeProducts Grid

variable {P : ℕ} {C A : ∀ i, frame.Γ i → LongBlocks W} {L q}
open ActiveRegister
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {i : ℕ}

local notation "input₀" => ThermalSamples.input u Y.V Y.free

variable {Z : Type} {F₀ : Z → Type} [∀ j, Fintype (F₀ j)]
  {ι : ∀ j, F₀ j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  (entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z)
variable {entry} {ν : Request (2 * f.π.a) d} {j : Test} {g : frame.Γ i}
  {b₀ : Fin (n i ν (decide (j = .H)))}

variable (v : SlotData q width δ Bc P C A ι J H η M entry i ν j g b₀)

/-- The displaced scalar is the stitched scalar on the same lift,
with the scalar chart fixed at the issued marking. -/
def SlotData.finalScalar :
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    (Y.V i).c.fuel.A v.1.scalar.Y := by
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  let levels := (W.shape.format width).levels r.window.lambda₀
  have ev := v.2
  by_cases hj : j = .H
  · rw [ite_eq_left hj] at ev
    exact scalarTarget frame.arc levels input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i (frame.arcFlags i g) (A i g) ev.val.2
  · rw [ite_eq_right hj] at ev
    exact scalarTarget frame.common levels input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i (frame.mainFlags i g) (C i g) ev.val.2

variable (h : OrdinaryData L δ Bc) (hs : seedDomain (u := u) i)
  (he : NearSplit q L P C A δ Bc i)

/-- The scalar chart of a linked slot has its prescribed endpoint. -/
def SlotData.PlacedEndpoint : Prop :=
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    Link.endpoint (s := v.1.seed h.seed_accuracy hs) (x := L.common i g) (y := L.arc i g)
      (η := tol) j (v.link h hs he).2 = v.finalScalar

/-- The final scalar used in the comparison of this link. -/
theorem SlotData.endpoint :
    SlotData.PlacedEndpoint v h hs he := by
  cases j <;> rfl

/-- The additive register map at an arc slot, in the original labels. -/
def SlotData.ArcRegister
    (b : Fin (n i ν true))
    (u₁ : SlotData q width δ Bc P C A ι J H η M entry i ν .H g b) : Prop :=
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    let p := u₁.1.seed h.seed_accuracy hs
    let l : Link p (L.arc i g) tol := (u₁.link h hs he).2
    let maps : BandCharts Y q W width P i frame.arc (A i g) u₁.1 tol := u₁.2
    let levels := (W.shape.format width).levels r.window.lambda₀
    l.e = (targets frame.arc levels input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i (frame.arcFlags i g) (A i g) maps.val.1 maps.val.2).e

/-- On an arc address, the link acts by exactly the regrouping of
the columns followed by the two issued chart changes. -/
theorem SlotData.arc_register
    (b : Fin (n i ν true))
    (u₁ : SlotData q width δ Bc P C A ι J H η M entry i ν .H g b) :
    SlotData.ArcRegister h hs he b u₁ :=
  rfl

/-- The additive register map at a common slot, in the original labels. -/
def SlotData.CommonRegister (hj : j ≠ .H) : Prop :=
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    let p := v.1.seed h.seed_accuracy hs
    let l : Link p (L.common i g) tol := by
      have hx := (v.link h hs he).2
      dsimp only at hx
      rw [ite_eq_right hj] at hx
      exact hx
    let maps : BandCharts Y q W width P i frame.common (C i g) v.1 tol := by
      have hx := v.2
      rw [ite_eq_right hj] at hx
      exact hx
    let levels := (W.shape.format width).levels r.window.lambda₀
    l.e = (targets frame.common levels input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i (frame.mainFlags i g) (C i g) maps.val.1 maps.val.2).e

/-- The corresponding regrouping for any of the four common tests. -/
theorem SlotData.common_register (hj : j ≠ .H) :
    SlotData.CommonRegister v h hs he hj := by
  cases j <;> first | rfl | exact (hj rfl).elim

private theorem carry {α : Type*} {x y : α} (eq : x = y) (p : α → Prop) (h : p y) : p x :=
  eq.symm ▸ h

variable (w : JointReading L δ Bc n (fun l _ _ => q.σ l)) (hi : i ∈ w.domain)
  (V : ∀ ν j g b, SlotData q width δ Bc P C A ι J H η M entry i ν j g b)

/-- The chosen reading is installed from exactly these marked pairs. -/
abbrev JointReading.HasSlots : Prop :=
  w.planted i hi = movingPlant (h := h) (hs := hs) (entry := entry)
      (fun ν j g b => (V ν j g b).link h hs he)

/-- The endpoint at a selected slot of the installed family. -/
def JointReading.SlotTarget
    (ν : Request (2 * f.π.a) d) (j : Test) (g : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) : Prop :=
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    HEq ((w.readings i hi).target ν j g b) (V ν j g b).finalScalar

set_option maxHeartbeats 400000 in
/-- Read the endpoint through the equality returned by `of_slots`.
The scalar type is stored inside the dependent pair of the plant. -/
theorem JointReading.target_at_slot
    (same : JointReading.HasSlots h hs he w hi V)
    (ν : Request (2 * f.π.a) d) (j : Test) (g : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) :
    JointReading.SlotTarget w hi V ν j g b := by
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  refine carry same (fun p => HEq (Link.endpoint (s := p.1.seed ν j g b)
    (x := L.common i g) (y := L.arc i g) (η := tol) j
    (p.2 ν j g b).1) (V ν j g b).finalScalar) ?_
  -- Expose the issued array before comparing its dependent fields.
  dsimp only [movingPlant, Plant.Linked.ofMoving, movingArray, MarkedArray.issue]
  exact heq_of_eq ((V ν j g b).endpoint h hs he)

/-- The initial seed and both depths at a selected slot. -/
def JointReading.SlotSeed
    (ν : Request (2 * f.π.a) d) (j : Test) (g : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) : Prop :=
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    let s := (w.planted i hi).1.seed ν j g b
    HEq s ((V ν j g b).1.seed h.seed_accuracy hs) ∧ s.J = J ∧ s.J' = J

set_option maxHeartbeats 400000 in
/-- The initial scalar, the disk and the two gates are carried by
this very seed. In particular its two depth parameters agree. -/
theorem JointReading.seed_at_slot
    (same : JointReading.HasSlots h hs he w hi V)
    (ν : Request (2 * f.π.a) d) (j : Test) (g : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) :
    JointReading.SlotSeed h hs w hi V ν j g b := by
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  refine carry same (fun p =>
    let s := p.1.seed ν j g b
    HEq s ((V ν j g b).1.seed h.seed_accuracy hs) ∧ s.J = J ∧ s.J' = J) ?_
  dsimp only [movingPlant, Plant.Linked.ofMoving, movingArray, MarkedArray.issue]
  exact ⟨HEq.rfl, rfl, rfl⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
