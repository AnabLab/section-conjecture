import SectionConjecture.LogBound.PriceChange.ValuedGrid
import SectionConjecture.LogBound.PriceChange.ValuedFrozen

/-!
# The common H point gates after transport to the physical belt

Trchoice 407–425. Apply the layout transport to the original, matched
common and arc lists. Keep the very same common points in the row identity
and the frozen letters at this index of the receiver.

For a successful pair choose ia = wit.lists.forward ic, order = wit.ob
and order' = wit.oa. The position equality is
`congrArg Prod.snd (wit.forward_position ic)`. Set the letter family to
`fun j => (U j).matrix l`. Pass the leg
`(rl iY).trans (Equiv.cast (congrArg PortLayout.port (layoutEq iY).symm))`
to receiver_on_two_lists at day τ l and use its second conclusion for
hV. The arc equation at that leg is also the leaf input of positiveAt_belt after frozen_placement.
The common tuple here is the whole tuple of the receiver test, including
the wind at the lowered unit. The positive tuple has its phases included.

The identified common grid at signal κ j is the output of Banks.Fits.grid_rows.
For collected_receiver_minus_at take point to be the point of the transported
common placement and project the displayed conjunction into hD, hG, hG', hV.
The remaining receiver inputs are the charge, bell and zero tolerance score.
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

local instance valuedJoinedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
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
    (hw : (Reg.prod (v.page η n) (M.prod (scalarPage s n))).Dyadic)
    (τ : ℕ → ℕ) (l : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw (τ l)

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y) (χ : A → Bool ↪ Y)
    (φ : L →+* qbar) (u : A → Air Y L (M (τ l) × scalarPage s n (τ l)))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

open OperandLetters PlacementMean

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

local notation "arc₀" =>
    arithmeticBanks η (fun j => HRead.moving (p j)) (fun j => HRead.scalar s (p j))
    n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
    (τ l) b χ φ u S last slot wind shift order

open Tensor PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.ShiftedLattice OAI.Analysis FlagTests ValuedCenter
open scoped ValuedScan

variable [HasFullValueGroup] {β : ChargeScale ℕ} (box : DenseValueField)
    (side : ℕ → Side) (price : ∀ j, NonarchimedeanPrice ℂ (β.t j))
    {X : Reg ℕ}

local notation "pages₀" => Reg.prod (v.page η n) (M.prod (scalarPage s n))
local notation "safe₀" => Reg.safe (FixedPorts.atDays (pages₀) τ) (ChargeScale.frost β box)

variable (step : β.step l = VolumeComparison.tick (τ l))
    (ia : Fin N)

local notation "product₀" iY:max =>
    ValuedReading.Product.reindex (T := X) (ValuedProducts.both side price (safe₀) 0 t q) iY
local notation "port₀" iY:max => ValuedProducts.reindexedLeg (Y := X) side price (safe₀) 0 t q iY

variable {A' Y' L' : Type} [Fintype A'] [Fintype Y'] [Field L'] [NumberField L']
    (p' : A' → HRead v) (b' : ∀ j, (p' j).moving.Chart Y')
    (χ' : A' → Bool ↪ Y') (φ' : L' →+* qbar)
    (u' : A' → Air Y' L' (M (τ l) × scalarPage s n (τ l)))
    {depth' : Y' → ℕ+} (S' : Y' → ℝ) (last' : GrowthBudget L' depth')
    (slot' : Y' ↪ Fin o) (wind' : Y' → ℕ+) (shift' : Y' → Circle)
    (order' : Fin N ≃ A' × Fin P)

local notation "common₀" =>
    arithmeticBanks η (fun j => HRead.moving (p' j)) (fun j => HRead.scalar s (p' j))
      n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
      (τ l) b' χ' φ' u' S' last' slot' wind' shift' order'

open FixedPorts

variable (ic : Fin N) {p₀ : ℕ} [Fact p₀.Prime]
    (E : LocalPriceExtension p₀) (σ : qbar →+* ℂ_[p₀]) (z : Y' → ℂ_[p₀])
    (V : (pairDesign fit F q hc K hz).α →
      (Matrix ((belt P (fun v => d (τ v))) l × X l) ((belt P (fun v => d (τ v))) l × X l) ℂ)ˣ)

local notation "rawArc" => Banks.row (arc₀) ia
local notation "rawCommon" => Banks.row (Banks.internal (common₀)) ic
local notation "rb" iY:max =>
    ValuedReading.Product.bank (receiverProduct (P := P) (m := fun v => d (τ v)) (product₀ iY)) l
local notation "rl" iY:max =>
    receiverLeg (P := P) (m := fun v => d (τ v)) (product₀ iY) (port₀ iY) l
local notation "lo" iY:max => Eq.symm (valued_layout (Y := X) (pages₀) τ box side price t l P d q iY
  (Prod.snd (order ia)) step)
local notation "layoutEq" iY:max => congrArg BeltLayout.M (lo iY)

set_option maxHeartbeats 400000 in
/-- Use the second conclusion of receiver_on_two_lists with the receiver
leg pulled back along the selected layout. Both conclusions below use
literally the same point family on the physical belt. -/
theorem arithmeticBanks_internal_valued
    (iY : ∀ j, ((safe₀) ◇ ampR (safe₀) q).toReg j ≃ X j)
    (same : (order ia).2 = (order' ic).2)
    (δ R₀ : ℝ) (dir : Bool)
    (ac : ∀ j, AbsoluteM (σ.comp φ') z ((rawCommon).placement.gates j).val)
    (bc : ∀ j, AbsoluteM (σ.comp φ') z ((rawCommon).placement.gates j).inv)
    (hV : ∀ j : (design₀).α, V j = frozenUnit E (σ.comp φ') z
      ((rl iY).trans (Equiv.cast (congrArg PortLayout.port (layoutEq iY).symm)))
      ((rawCommon).placement.gates j) (ac j) (bc j)) :
    let a := BeltLayout.placement (layoutEq iY) (rawArc).placement
    let c := BeltLayout.placement (layoutEq iY) (rawCommon).placement
    let g := atomGate c.point (fun j => glPerm (Puiseux Y' L') (a.ref j))
    ((rawCommon).gridSheet p₀ δ R₀ dir).data =
      ⟨(rb iY).W.gen.portLayout, Address (design₀).I (design₀).q,
        Address (design₀).J (design₀).q, alignTerm p₀ δ ((design₀).pair.term R₀ (!dir)),
        alignTerm p₀ δ ((design₀).pair.term R₀ dir), c.point, a.ref, 1, 1,
        (rl iY).symm ⁻¹' presentSet (order ia).2 (fun v => d (τ v)) X l,
        (rl iY).symm ⁻¹' futureSet (order ia).2 (fun v => d (τ v)) X l,
        (rb iY).sites, ⟨(rb iY).anchor, (rb iY).anchor.property⟩,
        align p₀ δ ((design₀).pair.radius R₀ (!dir)),
        align p₀ δ ((design₀).pair.radius R₀ dir)⟩ ∧
    ∃ (ha : ∀ j, AbsoluteM (σ.comp φ') z (g j).val)
      (hi : ∀ j, AbsoluteM (σ.comp φ') z (g j).inv),
      ∀ j : (design₀).α, V j = frozenUnit E (σ.comp φ') z (rl iY) (g j) (ha j) (hi j) := by
  have grid := arithmeticBanks_common_grid v η s n M P d hm hm' fit F q hc K hz D hw (τ l)
    p b χ φ u S last slot wind shift order p' b' χ' φ' u' S' last' slot' wind' shift' order'
    ia ic same p₀ δ R₀ dir
  exact BeltLayout.internal_on_belt (D := design₀) E (σ.comp φ') z V (lo iY) (rl iY)
    ⟨(bank₀).bank.anchor, (bank₀).bank.anchor.property⟩ ⟨(rb iY).anchor, (rb iY).anchor.property⟩
    (rawArc).placement (rawCommon).placement (alignTerm p₀ δ ((design₀).pair.term R₀ (!dir)))
    (alignTerm p₀ δ ((design₀).pair.term R₀ dir))
    (align p₀ δ ((design₀).pair.radius R₀ (!dir))) (align p₀ δ ((design₀).pair.radius R₀ dir))
    ((rawCommon).gridSheet p₀ δ R₀ dir).data ac bc ⟨grid, hV⟩

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
