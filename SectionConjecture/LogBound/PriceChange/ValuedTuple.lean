import SectionConjecture.LogBound.PriceChange.ValuedGrid
import SectionConjecture.LogBound.PriceChange.HReset
import SectionConjecture.LogBound.FullRows.CompiledMinus
import SectionConjecture.LogBound.ScanReading.Gates

/-!
# Reading the H tuple after the moving reset

The arc keeps its unprepared gates, reference and belt cuts at each
position. Only the false terminal is changed, before rounding and
before selecting the sign of the observation.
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

local instance valuedTupleSky : InterpolationSystem := recovery.sky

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

variable (r₀ : A → Equiv.Perm v.Y)

local notation "reset₀" => hResetPorts v η s n M P d fit F q hc K hz D hw (τ l) order r₀
local notation "lead₀" => Banks.row (Banks.resetOutputs (arc₀) (reset₀)) ia

set_option maxHeartbeats 400000 in
/-- The row hypothesis of positiveAt_belt, after the actual reset.
The false action remains attached to the false operand for both signs. -/
theorem arithmeticBanks_reset_grid
    (iY : ∀ j, ((safe₀) ◇ ampR (safe₀) q).toReg j ≃ X j)
    (p₀ : ℕ) (δ R₀ : ℝ) (dir : Bool) :
    let a : OperandSheets.Window (design₀) (bank₀).bank Y L := lead₀
    let h := congrArg FixedPorts.BeltLayout.M
      (FixedPorts.valued_layout (Y := X) (pages₀) τ box side price t l P d q iY
        (order ia).2 step).symm
    (a.gridSheet p₀ δ R₀ dir).data =
      ((onBelt (X := X) (m := fun v => d (τ v)) (product₀ iY) (port₀ iY) (order ia).2 l
        (FixedPorts.BeltLayout.placement h a.placement)
        (FixedPorts.BeltLayout.terminal h a.last)).sheet R₀ (!dir)).data.rounded p₀ δ := by
  let a : OperandSheets.Window (design₀) (bank₀).bank Y L := lead₀
  have hr := gridSheet_data_eq_round a p₀ δ R₀ dir
  have hb := FixedPorts.BeltLayout.data_on_belt (W := X) (n := fun v => d (τ v))
    (product₀ iY) (port₀ iY) (order ia).2 l a
    (FixedPorts.valued_layout (Y := X) (pages₀) τ box side price t l P d q iY
      (order ia).2 step) R₀ (!dir)
  exact hr.trans (congrArg (fun r : RowData Y L => r.rounded p₀ δ) hb)

set_option maxHeartbeats 400000 in
/-- The terminal hypothesis of positiveAt_belt after frozen_terminal. For T take the
two relative receiver gates at the charged sample, after untransfer.
The left action must agree with the reset tensor. The other gate
must act by the identity there. -/
theorem arithmeticBanks_reset_terminal {p₀ : ℕ} [Fact p₀.Prime]
    (E : LocalPriceExtension p₀) (σ : L →+* ℂ_[p₀]) (y : Y → ℂ_[p₀])
    (leg : (Fin (P * d (τ l)) × X l) ≃ (bank₀).bank.Leg)
    (T : Bool → (Matrix (X l) (X l) ℂ)ˣ)
    (first : ∀ ha hi, ScanReading.replicate (P * d (τ l)) (T false) =
      frozenUnit E σ y leg ((lead₀).last false) ha hi)
    (second : T true = 1) :
    ∀ b ha hi, ScanReading.replicate (P * d (τ l)) (T b) =
      frozenUnit E σ y leg ((lead₀).last b) ha hi := by
  intro b ha hi
  cases b
  · exact first ha hi
  · have h₁ : (lead₀).last true = 1 := by
      change (1 : (Block (bank₀).bank.W.gen.portLayout Y L)ˣ) *
        glPerm (Puiseux Y L) (1 : Equiv.Perm (bank₀).bank.Leg) = 1
      simp
    rw [frozenUnit_eq_one E σ y leg _ ha hi h₁, second]
    apply Units.ext
    simp only [ScanReading.replicate, Units.val_one, Matrix.one_kronecker_one]

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
