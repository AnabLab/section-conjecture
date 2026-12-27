import SectionConjecture.LogBound.PriceChange.HCollect
import SectionConjecture.LogBound.TorusLevels.MatchedData

/-!
# Matched grid rows of the collected menus

The two arithmetic banks share a day, scalar program and layout.
After taking the internal row the matched point and the rest of the
receiver data are identified together, in either order.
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
open scoped Alphabet Classical

local instance receiverDataSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

variable (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz
local notation "X₀" => v.page η n
local notation "Y₀" => scalarPage s n
local notation "time₀" => VolumeComparison.tick i

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y) (χ : A → Bool ↪ Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

open OperandLetters PlacementMean

variable {A' Y' L' : Type} [Fintype A'] [Fintype Y'] [Field L'] [NumberField L']
    (p' : A' → HRead v) (b' : ∀ j, (p' j).moving.Chart Y')
    (χ' : A' → Bool ↪ Y') (φ' : L' →+* qbar)
    (u' : A' → Air Y' L' (M i × scalarPage s n i))
    {depth' : Y' → ℕ+} (S' : Y' → ℝ) (last' : GrowthBudget L' depth')
    (slot' : Y' ↪ Fin o) (wind' : Y' → ℕ+) (shift' : Y' → Circle)
    (order' : Fin N ≃ A' × Fin P)

private theorem common_grid {T : Design} {X : Type} [Fintype X] {B : Scored.Bank X}
    (a : OperandSheets.Window T B Y L) (c : OperandSheets.Window T B Y' L')
    (hπ : a.placement.ref = c.placement.ref)
    (hp : a.present = c.present) (hf : a.future = c.future)
    (p₀ : ℕ) (δ price : ℝ) (dir : Bool) :
    (c.internal.gridSheet p₀ δ price dir).data =
    ⟨B.W.gen.portLayout, Address T.I T.q, Address T.J T.q,
      alignTerm p₀ δ (T.pair.term price (!dir)), alignTerm p₀ δ (T.pair.term price dir),
      c.placement.point, a.placement.ref, 1, 1, a.present, a.future, B.sites,
      ⟨B.anchor, B.anchor.property⟩, align p₀ δ (T.pair.radius price (!dir)),
      align p₀ δ (T.pair.radius price dir)⟩ := by
  rw [hπ, hp, hf]
  rfl

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

local notation "arc₀" => arithmeticBanks η (fun j => HRead.moving (p j)) (fun j => HRead.scalar s (p j))
    n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
    i b χ φ u S last slot wind shift order
local notation "common₀" =>
    arithmeticBanks η (fun j => HRead.moving (p' j)) (fun j => HRead.scalar s (p' j))
      n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
      i b' χ' φ' u' S' last' slot' wind' shift' order'

set_option maxHeartbeats 400000 in
/-- The common point gates below are precisely the prepared gates
of the common reading, with its original order. -/
theorem arithmeticBanks_common_grid (ia ic : Fin N) (same : (order ia).2 = (order' ic).2)
    (p₀ : ℕ) (δ price : ℝ) (dir : Bool) :
    letI a := (arc₀).row ia
    letI c := (common₀).row ic
    (c.internal.gridSheet p₀ δ price dir).data =
    ⟨(bank₀).bank.W.gen.portLayout, Address (design₀).I (design₀).q,
      Address (design₀).J (design₀).q, alignTerm p₀ δ ((design₀).pair.term price (!dir)),
      alignTerm p₀ δ ((design₀).pair.term price dir), c.placement.point, a.placement.ref,
      1, 1, a.present, a.future, (bank₀).bank.sites,
      ⟨(bank₀).bank.anchor, (bank₀).bank.anchor.property⟩,
      align p₀ δ ((design₀).pair.radius price (!dir)),
      align p₀ δ ((design₀).pair.radius price dir)⟩ :=
  common_grid (B := (bank₀).bank) ((arc₀).row ia) ((common₀).row ic)
    rfl (congrArg (bank₀).present same) (congrArg (bank₀).future same) p₀ δ price dir

set_option maxHeartbeats 400000 in
/-- The data transfer used in ReceiverReading.data_of_common. -/
theorem arithmeticBanks_commonRows (ia ic : Fin N) (same : (order ia).2 = (order' ic).2)
    (p₀ : ℕ) (δ price : ℝ) (dir : Bool) :
    (((common₀).internal.row ic).gridSheet p₀ δ price dir).data ∈
      (((arc₀).row ia).gridSheet p₀ δ price dir).data.commonRows Y' L' :=
  ⟨((common₀).row ic).placement.point,
    arithmeticBanks_common_grid v η s n M P d hm hm' fit F q hc K hz D hw i
      p b χ φ u S last slot wind shift order p' b' χ' φ' u' S' last' slot' wind' shift' order'
      ia ic same p₀ δ price dir⟩

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
