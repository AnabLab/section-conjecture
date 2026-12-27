import SectionConjecture.LogBound.TorusLevels.BeltPairs
import SectionConjecture.LogBound.TorusLevels.DirectIssue

/-!
# Original labels on the two issued H lists

Trchoice 348–405 and trmean 190–222. Registering a collected list
on its prescribed design keeps the entire variable alphabet, with
the orders, depths and phase data of those same variables.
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

local instance beltLabelsSky : InterpolationSystem := recovery.sky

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
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    {D₁ : OperandLetters.Design} (hd : pairDesign fit F q hc K hz = D₁)

/-- On the original alphabet the identification is the identity after
substitution of the prescribed design. -/
def atDesign_label :
    HSlots.BlockLabel ((a.atDesign hd).2.price false).block a.depth a.S a.slot a.wind a.shift := by
  cases hd
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Identify this list, on its actual registered count, with the
named arc or common alphabet. The order of the physical coordinates
is the supplied equivalence followed by the design identification. -/
def registered_label {h d₀ : ℕ} {Y₀ : Type} (T : Instructions h d₀ Y₀)
    (ν : Request h d₀) (y : Y₀) (design : pairDesign fit F q hc K hz = T.design i j ν y .H)
    {I : Type} {e : I → ℕ+} {S : I → ℝ} {slot : I → Fin (c₀.ordinary + c₀.privateDim)}
    {wind : I → ℕ+} {shift : I → Circle} (ord : I ≃ a.Y)
    (degree : ∀ x, a.depth (ord x) = e x) (depth : ∀ x, a.S (ord x) = S x)
    (position : ∀ x, a.slot (ord x) = slot x) (winding : ∀ x, a.wind (ord x) = wind x)
    (phase : ∀ x, a.shift (ord x) = shift x) :
    HSlots.BlockLabel ((a.atDesign design).2.registered T ν y .H).block e S slot wind shift :=
  let g := a.atDesign_label design
  ⟨ord.trans g.order, fun x => (g.degree _).trans (degree x),
    fun x => (g.depth _).trans (depth x), fun x => (g.position _).trans (position x),
    fun x => (g.winding _).trans (winding x), fun x => (g.phase _).trans (phase x)⟩

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
