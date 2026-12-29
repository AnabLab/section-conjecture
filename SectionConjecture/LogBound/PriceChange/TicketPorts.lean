import SectionConjecture.LogBound.PriceChange.BeltPosition
import SectionConjecture.LogBound.TorusLevels.IssuedDay

/-!
# The issued chart on the two sets of H wires

Use the registration maps to specify the embeddings and both marked branches
of the ordered trace. The preimage of the clock in the lead substitution
is the single time variable. Trchoice 89–104 and trmean 217–250.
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

attribute [local instance] beltPositionSky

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

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    {r₀ : ℕ} {α₀ charge : ℝ}
    (b : RoleSlots.BeltAxes Δ c₀.ordinary c₀.privateDim r₀ α₀ charge)
    (σ : ℝ) {I : Type} (leg : I ↪ RoleSlots.Arc Δ) (both : RoleSlots.Common Δ ↪ I)

namespace Position

open RoleSlots

variable {a b σ}

/-- Place the extended wire on the complete arc alphabet. -/
def leadPort (p : a.Position b σ (Function.Embedding.refl _) shared) :
    Option Δ ⊕ Bool ⊕ Δ ↪ a.Y :=
  arcWire.trans p.order.toEmbedding

/-- All three comparison hypotheses and the marked axes for the lead list
of the ordered trace, including the degree used by the local prices. -/
theorem lead_coordinates (p : a.Position b σ (Function.Embedding.refl _) shared)
    (τ : qbar →+* ℂ) :
    let ψ := p.leadPort
    let ℓ := issuedBranch τ b.ord b.dep k σ
    (∀ x, ψ (.inr x) = p.view.port (wire x)) ∧
    (∀ x, a.depth (ψ (.inl x)) = b.ord.extra x) ∧
    (∀ x, a.S (ψ (.inl x)) = b.dep.arc k σ (.inl x)) ∧
    (∀ t : Bool, ψ (cond t (.inr (.inl true)) (.inr (.inl false))) = a.ax t) ∧
    a.S (ψ (.inr (.inl true))) = ℓ.S true ∧ a.S (ψ (.inr (.inl false))) = ℓ.S false ∧
    a.depth ∘ ψ = Sum.elim b.ord.extra (b.ord.common ∘ wire) := by
  refine ⟨fun _ => rfl, fun x => p.degree (.inl x), fun x => p.depth (.inl x),
    ?_, p.depth (shared (RoleSlots.moving true)), p.depth (shared (RoleSlots.moving false)), ?_⟩
  · intro t
    cases t <;> exact p.moving _
  · exact (funext fun x => p.degree (arcWire x)).trans b.ord.wire_orders

/-- Exactly the clock receives the charge at height one. -/
theorem lead_clock (p : a.Position b σ (Function.Embedding.refl _) shared)
    (x : Option Δ ⊕ Bool ⊕ Δ) :
    p.leadPort x = p.order time ↔ x = .inl none := by
  change p.leadPort x = p.leadPort (.inl none) ↔ _
  exact p.leadPort.injective.eq_iff

/-- The shared substitution has the same axes and order on the inside list. -/
theorem inside_coordinates (p : a.Position b σ shared (Function.Embedding.refl _))
    (τ : qbar →+* ℂ) :
    let ψ := wire.trans p.view.port
    let ℓ := issuedBranch τ b.ord b.dep k σ
    (∀ t : Bool, ψ (cond t (.inl true) (.inl false)) = a.ax t) ∧
    a.S (ψ (.inl true)) = ℓ.S true ∧ a.S (ψ (.inl false)) = ℓ.S false ∧
    a.depth ∘ ψ = b.ord.common ∘ wire := by
  refine ⟨?_, p.depth (RoleSlots.moving true), p.depth (RoleSlots.moving false),
    funext fun t => p.degree (wire t)⟩
  intro t
  cases t <;> exact p.moving _

end Position
end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
