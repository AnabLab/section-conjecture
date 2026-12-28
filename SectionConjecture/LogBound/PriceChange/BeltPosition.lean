import SectionConjecture.LogBound.PriceChange.BeltLabels
import SectionConjecture.LogBound.PriceChange.IssuedSlotsBelt
import SectionConjecture.LogBound.TorusLevels.BeltIssue

/-!
# Identify the same H coordinates before and after registration

Use the full arc alphabet on the lead list and its shared part on the common list.
The very same map supplies the registered label for the packet and the two chart
axes for the trace comparison (trmean 190–268).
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

local instance beltPositionSky : InterpolationSystem := recovery.sky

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

/-- The two choices of `(leg, both)` are `(refl, shared)` and `(shared, refl)`. -/
structure Position where
  order : I ≃ a.Y
  joint : ∀ x, leg (both x) = RoleSlots.shared x
  moving : ∀ x, order (both (RoleSlots.moving x)) = a.ax x
  scalar : ∀ x, order (both (RoleSlots.scalar x)) = a.ξ x
  degree : ∀ x, a.depth (order x) = b.ord.arc (leg x)
  depth : ∀ x, a.S (order x) = b.dep.arc k σ (leg x)
  slot : ∀ x, a.slot (order x) = b.layout.arc (leg x)
  winding : ∀ x, a.wind (order x) = b.wind (leg x)
  phase : ∀ x, a.shift (order x) = b.shift (leg x)

namespace Position
variable {a b σ leg both} (pos : a.Position b σ leg both)

/-- The registered block keeps the order and both depths of the issued coordinates. -/
def label {h d₀ : ℕ} {Y₀ : Type} (T : Instructions h d₀ Y₀)
    (ν : Request h d₀) (y : Y₀) (design : pairDesign fit F q hc K hz = T.design i j ν y .H) :
    HSlots.BlockLabel ((a.atDesign design).2.registered T ν y .H).block
      (b.ord.arc ∘ leg) (b.dep.arc k σ ∘ leg) (b.layout.arc ∘ leg)
      (b.wind ∘ leg) (b.shift ∘ leg) :=
  a.registered_label T ν y design pos.order pos.degree pos.depth pos.slot pos.winding pos.phase

/-- Restrict the same placement to the moving and scalar part of the diagram. -/
def view : a.RoleView b.layout b.wind b.shift b.ord b.dep σ where
  port := both.trans pos.order.toEmbedding
  moving := pos.moving
  scalar := pos.scalar
  slot x := (pos.slot (both x)).trans (congrArg b.layout.arc (pos.joint x))
  winding x := (pos.winding (both x)).trans (congrArg b.wind (pos.joint x))
  phase x := (pos.phase (both x)).trans (congrArg b.shift (pos.joint x))
  order x := (pos.degree (both x)).trans (congrArg b.ord.arc (pos.joint x))
  depth x := (pos.depth (both x)).trans (congrArg (b.dep.arc k σ) (pos.joint x))

end Position
end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
