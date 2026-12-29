import SectionConjecture.LogBound.PriceChange.ArithmeticWindow
import SectionConjecture.LogBound.PriceChange.ArithmeticPrice
import SectionConjecture.LogBound.PriceChange.FixedBanks

/-!
# The arithmetic banks before the sample

Trchoice §23.1 and Proof-PrescribedRows §§1–4. The windows
are in the order of the prescribed marked list. All slots,
field embeddings, prices and terminal actions are parameters.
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

local instance arithmeticBanksSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {A Y L : Type} [Fintype A] [Fintype Y] [Field L] [NumberField L]
    {B : A → Type} [∀ j, Fintype (B j)] {ι : ∀ j, B j → Type}
    [∀ j b, Finite (ι j b)] {k J α : ℝ} (η : ℝ) {η' : A → ℝ}
    (p : ∀ j, Moving (ι j) k J α) (s : ∀ j, Program k (η' j) J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : ∀ j, (p j).prep.meal.menu = m)
    (hm' : ∀ j, (s j).prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : ∀ j, DigitLayout ((p j).page η n) M (scalarPage (s j) n) (pairSites k m m') r)
    (hw : ∀ j, (((p j).page η n).prod (M.prod (scalarPage (s j) n))).Dyadic)
    (i : ℕ) (b : ∀ j, (p j).Chart Y) (χ : A → Bool ↪ Y) (φ : L →+* qbar)
    (u : ∀ j, Air Y L (M i × scalarPage (s j) n i)) {depth : Y → ℕ+} (S : Y → ℝ)
    (last : GrowthBudget L depth) {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+)
    (shift : Y → Circle) {N : ℕ} (order : Fin N ≃ A × Fin P)

/-- The complete bank at the arithmetic time, in the given marking
and window order. The last allowance is common to all rows. -/
def arithmeticBanks : Banks (pairDesign fit F q hc K hz) N o :=
  FixedPorts.assemble φ S (cutbackPrice η p s b χ φ n i last) slot wind shift fun a =>
    let j := (order a).1
    arithmeticRow (p j) η (s j) n M P d (hm j) (hm' j) fit F q hc K hz
      (D j) (hw j) i (order a).2 (VolumeComparison.tick i) (b j) (χ j) φ (u j)

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
