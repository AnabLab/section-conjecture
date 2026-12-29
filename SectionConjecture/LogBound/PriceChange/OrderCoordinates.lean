import SectionConjecture.LogBound.TraceCharts.OriginalPort
import SectionConjecture.LogBound.PriceChange.BeltDay
import SectionConjecture.LogBound.PriceChange.BeltPosition

/-!
# The dimensions, axes and ordinary slots of the original arc reading

Trchoice 407–421. Keep the field and the chart of each marked row.
Only its ordinal changes under the unwindowed numbering.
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

attribute [local instance] beltDaySky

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
    (units₀ : a.A → Air a.Y a.L (M i × scalarPage s n i))
    (ρ : a.A → Equiv.Perm v.Y)

local notation "design₀" => pairDesign fit F q hc K hz
open Plant.Readings (packetOrder)

variable {B₁ C₁ : ℕ} (size : N = B₁ * P) (marks : B₁ = C₁) (index : Fin C₁ ≃ a.A)

open RoleSlots

variable {Δ : Type} {r₀ : ℕ} {α₀ charge : ℝ}
  {axes : BeltAxes Δ c₀.ordinary c₀.privateDim r₀ α₀ charge} {σ : ℝ}
  (pos : a.Position axes σ (Function.Embedding.refl _) shared)
  (he : a.depth ∘ a.ξ = s.ℓ.e) (hs : a.S ∘ a.ξ = s.ℓ.S)

local notation "raw" => a.dayOrder units₀ ρ index he hs

include pos in
set_option maxHeartbeats 400000 in
/-- All three comparisons use the same mark. The two moving axes are
the prescribed ones, and the passive coordinates avoid all private slots. -/
theorem original_coordinates (branch : PrescribedBranch ℂ)
    (hd : branch.d = axes.ord.em)
    (hS : ∀ b : Bool, branch.S b = if b then k ^ σ else axes.dep.Sm.val)
    (read : ∀ j, (a.p j).ℓ.d = axes.ord.em ∧ ∀ t x,
      (a.b j).wire t x ∈ Set.range (arcWire.trans pos.order.toEmbedding))
    (l : Fin C₁) :
    let x := (raw).2.1 l
    branch.d = x.data.moving.ℓ.d ∧
    (∀ t b, (raw).2.2.S (x.chart.wire t ((x.data.moving.r t).axis b)) = branch.S b) ∧
    ∀ t (u : x.data.moving.Passive t), ((raw).2.2.slot (x.chart.wire t u.val)).val < c₀.ordinary := by
  refine ⟨hd.trans (read (index l)).1.symm, ?_, ?_⟩
  · intro t b
    refine (congrArg a.S (((a.b (index l)).active t b).trans
      (congrArg (fun e : Bool ↪ a.Y => e b) (a.axis (index l))))).trans ?_
    rw [hS]
    cases b
    · exact pos.view.moving_data.2.2.2
    · exact pos.view.moving_data.2.2.1
  · intro t u
    exact SeedLines.ordinary_of_arc_port axes.layout pos.order a.slot pos.slot
      ((a.b (index l)).wire t) (((a.p (index l)).moving.r t).axis)
      (fun b => ((a.b (index l)).active t b).trans
        ((congrArg (fun e : Bool ↪ a.Y => e b) (a.axis (index l))).trans (pos.moving b).symm))
      u.val u.property ((read (index l)).2 t u.val)

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
