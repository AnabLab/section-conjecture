import SectionConjecture.LogBound.PriceChange.ValuedOrder
import SectionConjecture.LogBound.PriceChange.RcvData

/-!
# The actual collected H row on a selected receiver day

Trwindow 209–222 and trchoice 407–425. The two lists are in their
arithmetic order. The receiver leg may reindex the active register.
Round the prescribed terms and the fills before taking the sign.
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

local instance valuedGridSky : InterpolationSystem := recovery.sky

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

omit [HasFullValueGroup] in
/-- The sheet on the grid is the opposite-directed sheet rounded at the issued price. -/
theorem gridSheet_data_eq_round {T : Design} {A : Type} [Fintype A] {B : Scored.Bank A}
    (a : OperandSheets.Window T B Y L) (p₀ : ℕ) (δ R₀ : ℝ) (dir : Bool) :
    (a.gridSheet p₀ δ R₀ dir).data = (a.sheet R₀ (!dir)).data.rounded p₀ δ := by
  cases dir <;> rfl

set_option maxHeartbeats 400000 in
/-- The rounded lead at its physical position. The layout equality also
specifies the transport of the terminal units at that same sample. -/
theorem arithmeticBanks_valued_grid
    (iY : ∀ j, ((safe₀) ◇ ampR (safe₀) q).toReg j ≃ X j)
    (p₀ : ℕ) (δ R₀ : ℝ) (dir : Bool) :
    let a : OperandSheets.Window (design₀) (bank₀).bank Y L := (arc₀).row ia
    let h := congrArg FixedPorts.BeltLayout.M
      (FixedPorts.valued_layout (Y := X) (pages₀) τ box side price t l P d q iY
        (order ia).2 step).symm
    (a.gridSheet p₀ δ R₀ dir).data =
      ((onBelt (X := X) (m := fun v => d (τ v)) (product₀ iY) (port₀ iY) (order ia).2 l
        (FixedPorts.BeltLayout.placement h a.placement)
        (FixedPorts.BeltLayout.terminal h a.last)).sheet R₀ (!dir)).data.rounded p₀ δ := by
  let a : OperandSheets.Window (design₀) (bank₀).bank Y L := (arc₀).row ia
  refine (gridSheet_data_eq_round a p₀ δ R₀ dir).trans ?_
  have hrow := FixedPorts.valued_window (Y := X) (pages₀) τ box side price t l P d
    (design₀) (fun j => (D.digits j).padded) (fun j => (D.digits j).config hw)
    (fun j => (D.digits j).order) (order ia).2 step iY a.placement.motion a.last R₀ (!dir)
  exact congrArg (fun r : RowData Y L => r.rounded p₀ δ) hrow

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
