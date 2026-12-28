import SectionConjecture.LogBound.InternalSheets.AxesSamples
import SectionConjecture.LogBound.PriceChange.IssuedRoles
import SectionConjecture.LogBound.PriceChange.BeltForms

/-!
# Shared moving and scalar samples on the two physical H lists

Trmean 217–250 and 316–323. Use the common coordinates of the actual
role layout. The scalar auxiliary variable is ordinary but is disjoint
from the selected increments, just as the three private variables are.
All comparisons take place after compilation, in either order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

local instance beltSlotSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C₁ ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C₁) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}
    {Δ : Type}

namespace BeltRows

/-- The cusp order on a collected row is that of every issued shot. -/
theorem cusp_order
    (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (u : a.A) (t : B × Fin v.N) :
    a.depth (a.ax false) = (a.p u).ℓ.d := by
  rw [a.order_eq u, ← a.axis u, ← (a.b u).active t false]
  exact (congrFun ((a.b u).orders t) (((a.p u).moving.r t).axis false)).trans
    (((a.p u).moving.r t).orders false)

/-- The literal restrictions of the physical slot data. Use the identity
on the common list and RoleSlots.shared on the arc list. The field, gates,
occurrences and their ordering do not enter this restriction. -/
structure RoleView
    (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (layout : RoleSlots.Slots Δ c₀.ordinary c₀.privateDim)
    (wind : RoleSlots.Arc Δ → ℕ+) (shift : RoleSlots.Arc Δ → Circle)
    (ord : RoleSlots.Orders) (dep : RoleSlots.Depths) (σ : ℝ) where
  port : RoleSlots.Common Δ ↪ a.Y
  moving : ∀ b, port (RoleSlots.moving b) = a.ax b
  scalar : ∀ b, port (RoleSlots.scalar b) = a.ξ b
  slot : ∀ x, a.slot (port x) = layout.common x
  winding : ∀ x, a.wind (port x) = wind (RoleSlots.shared x)
  phase : ∀ x, a.shift (port x) = shift (RoleSlots.shared x)
  order : ∀ x, a.depth (port x) = ord.common x
  depth : ∀ x, a.S (port x) = dep.common k σ x

variable {layout : RoleSlots.Slots Δ c₀.ordinary c₀.privateDim}
    {wind : RoleSlots.Arc Δ → ℕ+} {shift : RoleSlots.Arc Δ → Circle}
    {ord : RoleSlots.Orders} {dep : RoleSlots.Depths} {σ : ℝ}

namespace RoleView

variable {a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env}
    (C : a.RoleView layout wind shift ord dep σ)

include C in
/-- The four inputs of the moving sample comparison, before marking. -/
theorem moving_data :
    a.depth (a.ax true) = 1 ∧ a.depth (a.ax false) = ord.em ∧
    a.S (a.ax true) = k ^ σ ∧ a.S (a.ax false) = dep.Sm.val := by
  rw [← C.moving true, ← C.moving false]
  exact ⟨C.order (RoleSlots.moving true), C.order (RoleSlots.moving false),
    C.depth (RoleSlots.moving true), C.depth (RoleSlots.moving false)⟩

include C in
/-- The scalar cusp depth used for the fixed Tate ink. -/
theorem scalar_depth : a.S (a.ξ false) = dep.Ss.val := by
  rw [← C.scalar false]
  exact C.depth (RoleSlots.scalar false)

end RoleView

variable {g : ℕ} {I : Type}
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (dir : Bool)
    (norm weight : ℝ) {strike : ℝ} (hq : |strike| ≤ cap)
    (common : I → BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (C : ∀ a, (common a).RoleView layout wind shift ord dep σ)
    (ix : Fin g ↪ Δ) (ref : I)

local notation "mark₀" x:max =>
  GateBlock.marked (BeltRows.compiled x p₀ hδ dir) norm weight hq

/-- Only the chart increments are integrated. Their inclusion in the
full packet alphabet can be proper. The anchor precedes the draw. -/
def issuedAxes :
    CommonAxes (c := c₀) (fun a => mark₀ (common a)) g (dep.delta.val * k) :=
  CommonAxes.ofPositions (c := c₀) (m := fun a => mark₀ (common a)) ref
    (fun a l => (C a).port (RoleSlots.perturb (ix l))) (ix.trans layout.increment)
    ⟨fun l => wind (RoleSlots.shared (RoleSlots.perturb (ix l))) *
        ord.common (RoleSlots.perturb (ix l)),
      fun l => shift (RoleSlots.shared (RoleSlots.perturb (ix l))) ^
        (ord.common (RoleSlots.perturb (ix l)) : ℕ)⟩
    (fun a l => ((C a).slot _).trans (layout.perturb_slot (ix l)))
    (fun a l => (C a).depth (RoleSlots.perturb (ix l)))
    (fun a l => congrArg₂ (fun (m n : ℕ+) => m * n)
      ((C a).winding (RoleSlots.perturb (ix l))) ((C a).order (RoleSlots.perturb (ix l))))
    (fun a l => congrArg₂ (fun (u : Circle) (e : ℕ+) => u ^ (e : ℕ))
      ((C a).phase (RoleSlots.perturb (ix l))) ((C a).order (RoleSlots.perturb (ix l))))

/-- At the actual common coordinate, both identifications needed by ReadsBoth. -/
theorem issuedAxes_wire (a : I) :
    let axes := issuedAxes p₀ hδ dir norm weight hq common C ix ref
    let ψ := RoleSlots.wire.trans (C a).port
    (mark₀ (common a)).e ∘ ψ = ord.common ∘ RoleSlots.wire ∧
      ∀ l, ψ (.inr (ix l)) = axes.axis a l := by
  exact ⟨funext fun t => (C a).order (RoleSlots.wire t), fun _ => rfl⟩

set_option maxHeartbeats 400000 in
/-- Use the first conjunction for covered_belts and the second for
compiled_shot_tags. Both use a single arbitrary active reference label
and the very same ordinary partition. -/
theorem issued_shared
    (arc : I → BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (A : ∀ a, (arc a).RoleView layout wind shift ord dep σ)
    (a₀ a : I) (y : Bool) :
    let sl := (issuedAxes p₀ hδ dir norm weight hq common C ix ref).slots
    (SharedSlot sl (mark₀ (common a₀)) (mark₀ (arc a)) ((common a₀).ξ y) ((arc a).ξ y) ∧
      SharedSlot sl (mark₀ (common a₀)) (mark₀ (common a)) ((common a₀).ξ y) ((common a).ξ y)) ∧
    (SharedSlot sl (mark₀ (common a₀)) (mark₀ (arc a)) ((common a₀).ax y) ((arc a).ax y) ∧
      SharedSlot sl (mark₀ (common a₀)) (mark₀ (common a)) ((common a₀).ax y) ((common a).ax y)) := by
  intro sl
  let axes := issuedAxes p₀ hδ dir norm weight hq common C ix ref
  have same (row : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
      (U : row.RoleView layout wind shift ord dep σ)
      (t : RoleSlots.Common Δ) (h : ∀ z, t ≠ RoleSlots.perturb z) :
      SharedSlot axes.slots (mark₀ (common a₀)) (mark₀ row) ((C a₀).port t) (U.port t) := by
    refine ⟨fun l hl => ?_, ((C a₀).slot t).trans (U.slot t).symm,
      ((C a₀).winding t).trans (U.winding t).symm, ((C a₀).phase t).trans (U.phase t).symm,
      ((C a₀).order t).trans (U.order t).symm, ((C a₀).depth t).trans (U.depth t).symm⟩
    apply h (ix l)
    apply (C a₀).port.injective
    apply (common a₀).slot.injective
    exact hl.trans (axes.position a₀ l).symm
  have hξ (z : Δ) : RoleSlots.scalar y ≠ RoleSlots.perturb z := by
    intro he
    cases y <;> cases he
  have hax (z : Δ) : RoleSlots.moving y ≠ RoleSlots.perturb z := by
    intro he
    cases he
  rw [← (C a₀).scalar y, ← (A a).scalar y, ← (C a).scalar y,
    ← (C a₀).moving y, ← (A a).moving y, ← (C a).moving y]
  exact ⟨⟨same _ (A a) _ hξ, same _ (C a) _ hξ⟩,
    same _ (A a) _ hax, same _ (C a) _ hax⟩

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
