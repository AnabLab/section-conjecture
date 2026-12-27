import SectionConjecture.LogBound.PriceChange.ResetEquality

/-!
# Unchanged coordinates on the common rows

Trmark 306–319. The four common tests can use the same comparison
as the arc test by taking the identity change of marking. The resulting
bank agrees on its entire record, including both terminal actions.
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

local instance resetCommonSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace PriceChange.FixedPorts

theorem resetPorts_one {δ : Type} (X Z Y : Reg δ) (i : δ) (n : ℕ)
    (a : Padded (X.prod (Z.prod Y)) i n) :
    resetPorts X Z Y i n a 1 = fun _ => 1 := by
  funext b
  cases b
  · apply Equiv.ext
    intro x
    change a.2.2 (a.2.2.symm x) = x
    exact a.2.2.apply_symm_apply _
  · rfl

end PriceChange.FixedPorts

namespace OperandSheets.Banks

attribute [local instance] finite field number ports

theorem resetOutputs_one {D : OperandLetters.Design} {h o : ℕ} (A : Banks D h o) :
    A.resetOutputs (fun _ _ => 1) = A := by
  simp only [resetOutputs, map_one, mul_one]

end OperandSheets.Banks

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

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

set_option maxHeartbeats 400000 in
/-- All placements, both terminal actions and the price agree with the
raw data for every day and both address projections. -/
theorem arithmeticResetBanks_one :
    arithmeticResetBanks η p s n M P d hm hm' fit F q hc K hz D hw i b χ φ u
      S last slot wind shift order (fun _ => 1) =
    arithmeticBanks η p s n M P d hm hm' fit F q hc K hz D hw i b χ φ u
      S last slot wind shift order := by
  have id (j : A) : (p j).activeReset η n i 1 = 1 := by
    apply Equiv.ext
    intro x
    rfl
  simp only [arithmeticResetBanks, id, FixedPorts.resetPorts_one]
  exact Banks.resetOutputs_one _

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
