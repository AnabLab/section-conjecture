import SectionConjecture.LogBound.PriceChange.ResetEntry
import SectionConjecture.LogBound.PriceChange.BeltObservation

/-!
# Change the observation of the ordinary reset entries

Trchoice 348–425. Fix the entries at issue, including the layout and
both last actions. Each position can have its own pair of preparations.
At a successful label compare the actual units and the prices on the
issued axes before repeating the entries over windows.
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

local instance observedResetSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

namespace ResetEntry

variable {k J α η : ℝ} {Y L : Type} [Fintype Y] [Field L] [NumberField L]
    {n : ℕ} {M : Reg ℕ} {i : ℕ} {m m' : Menu} {R : Type} {r : R → List ℝ}

local notation "Entry₀" => ResetEntry k J α η n M i m m' r Y L

/-- Retain the original pair and its placement as the reference observation. -/
def original (x : Entry₀) : Σ p : HRead x.data.moving, p.moving.Chart Y :=
  ⟨⟨x.data.moving.ℓ, x.data.moving.σ, x.data.moving.r⟩, x.chart⟩

/-- Change the reading at a single mark without changing either terminal action. -/
def atObservation (x : Entry₀) (o : Σ p : HRead x.data.moving, p.moving.Chart Y) : Entry₀ :=
  resetEntry o.1.moving (o.1.scalar x.data.scalar) x.left x.right x.digits x.warm
    o.2 x.axes x.terminal x.reset

variable {A : Type} [Fintype A] (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {t C ζ : ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (φ : L →+* qbar) {depth : Y → ℕ+} (S : Y → ℝ)
    (last : GrowthBudget L depth) {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+)
    (shift : Y → Circle) {N : ℕ} (order : Fin N ≃ A × Fin P)

set_option maxHeartbeats 400000 in
/-- Use the actual occurrence in every window, on the issued register and
with the original price. There is no change of order or reference frame. -/
theorem banks_atObservation
    (x : A → ResetEntry k J α η n M i m m' r Y L)
    (y : ∀ j : A, Σ p : HRead (x j).data.moving, p.moving.Chart Y)
    (same : ∀ j : A, HRead.SameUnits (B := (x j).data.B)
      (k := k) (J := J) (α := α) (v := (x j).data.moving) (ι := (x j).data.ι)
      (x j).left η n i φ depth (y j) (x j).original) :
    banks P d fit F q hc K hz φ S last slot wind shift order
      (fun j => (x j).atObservation (y j)) =
    banks P d fit F q hc K hz φ S last slot wind shift order x := by
  have cost : cutbackPrice η (fun j => (y j).1.moving)
      (fun j => (y j).1.scalar (x j).data.scalar) (fun j => (y j).2)
      (fun j => (x j).axes) φ n i last =
      cutbackPrice η (fun j => (x j).data.moving) (fun j => (x j).data.scalar)
        (fun j => (x j).chart) (fun j => (x j).axes) φ n i last := by
    unfold cutbackPrice arithmeticPrice
    exact congrArg (fun g => GroupBudget.price g
      (fun j : A => ((x j).data.scalar.scalarBudget φ n i
        ((x j).data.scalar.P.cutback (x j).data.scalar.d)).rename (x j).axes depth)
      last) (funext fun j => (same j).price)
  unfold banks
  rw [arithmeticResetBanks_assemble, arithmeticResetBanks_assemble]
  dsimp only [atObservation, resetEntry, entryPrograms]
  erw [cost]
  apply congrArg (FixedPorts.assemble φ S _ slot wind shift)
  funext a
  let j := (order a).1
  have haxis : (y j).2.axis = (x j).chart.axis := (same j).axis
  have hmove : ∀ l, (y j).1.moving.chartUnits η (y j).2 n i (x j).left l =
      (x j).data.moving.chartUnits η (x j).chart n i (x j).left l := (same j).moving
  unfold arithmeticResetRow
  erw [haxis, funext hmove]
  rfl

end ResetEntry
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
