import SectionConjecture.LogBound.PriceChange.ArithmeticBanks
import SectionConjecture.LogBound.PriceChange.HReset
import SectionConjecture.LogBound.PriceChange.ResetPair

/-!
# Arithmetic banks with the marked output changes

Trmean 23–35 and 190–222. The permutation of each original moving
alphabet is fixed before the number of replicas and the port order.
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

local instance resetEqualitySky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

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
    (ρ : ∀ j, Equiv.Perm (p j).Y)

set_option maxHeartbeats 400000 in
/-- Use the nominated output change in every copy of each marking.
Both the scalar schedule and the motion are the original ones. -/
def arithmeticResetBanks : Banks (pairDesign fit F q hc K hz) N o :=
  (arithmeticBanks η p s n M P d hm hm' fit F q hc K hz D hw i b χ φ u
    S last slot wind shift order).resetOutputs fun a =>
      let j := (order a).1
      let X₀ := (p j).page η n
      let Y₀ := scalarPage (s j) n
      let pages := X₀.prod (M.prod Y₀)
      FixedPorts.resetPorts X₀ M Y₀ i (P * d i)
        ⟨FixedPorts.pad pages q,
          (FixedPorts.bank pages P d t (VolumeComparison.tick i) q i).W.gen.portLayout,
          FixedPorts.leg pages P d t (VolumeComparison.tick i) q i⟩
        ((p j).activeReset η n i (ρ j))

set_option maxHeartbeats 400000 in
/-- Assembling the changed terminal units directly gives the same
bank as the output changes on the original rows. -/
theorem arithmeticResetBanks_assemble :
    arithmeticResetBanks η p s n M P d hm hm' fit F q hc K hz D hw i b χ φ u
      S last slot wind shift order ρ =
    FixedPorts.assemble φ S (PriceChange.cutbackPrice η p s b χ φ n i last)
      slot wind shift (fun a =>
        let j := (order a).1
        arithmeticResetRow (p j) η (s j) n M P d (hm j) (hm' j) fit F q hc K hz
          (D j) (hw j) i (order a).2 (VolumeComparison.tick i) (b j) (χ j) φ (u j)
          ((p j).activeReset η n i (ρ j))) := rfl

set_option maxHeartbeats 400000 in
/-- Compare banks before and after fixing the replica, the mode
register and the number of windows along a selected sample. -/
theorem arithmeticResetBanks_eq {n' P' : ℕ} [NeZero P'] {M' : Reg ℕ}
    (D' : ∀ j, DigitLayout ((p j).page η n') M' (scalarPage (s j) n') (pairSites k m m') r)
    (hw' : ∀ j, (((p j).page η n').prod (M'.prod (scalarPage (s j) n'))).Dyadic)
    (u' : ∀ j, Air Y L (M' i × scalarPage (s j) n' i))
    (order' : Fin N ≃ A × Fin P') (hn : n = n') (hM : M = M') (hP : P = P')
    (hD : HEq D D') (hu : HEq u u')
    (h₁ : ∀ a, (order a).1 = (order' a).1)
    (h₂ : ∀ a, (order a).2.val = (order' a).2.val) :
    arithmeticResetBanks η p s n M P d hm hm' fit F q hc K hz D hw i b χ φ u
      S last slot wind shift order ρ =
    arithmeticResetBanks η p s n' M' P' d hm hm' fit F q hc K hz D' hw' i b χ φ u'
      S last slot wind shift order' ρ := by
  subst n' M' P'
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hu
  have h : order = order' := Equiv.ext fun a => Prod.ext (h₁ a) (Fin.ext (h₂ a))
  subst order'
  rfl

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
