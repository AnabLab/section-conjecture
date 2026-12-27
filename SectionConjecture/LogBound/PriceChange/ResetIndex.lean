import SectionConjecture.LogBound.PriceChange.ResetEquality

/-!
# Transport a reset bank from its recorded occurrence order

Trmean 190–222. All rows in the packet use their original occurrence
and window index. The two maxima in the price are unchanged when the
occurrence alphabet is named by the copied positions of a reading.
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

local instance resetIndexSky : InterpolationSystem := recovery.sky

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

variable {A' : Type} [Fintype A'] (e : A' ≃ A)

omit [Fintype Y] in
private theorem sup_comp_order (f : A → GrowthBudget L depth) :
    Finset.univ.sup (fun j => f (e j)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun j _ => Finset.le_sup (f := f) (Finset.mem_univ (e j))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨x, rfl⟩ := e.surjective j
    exact Finset.le_sup (f := fun j => f (e j)) (Finset.mem_univ x)

omit [Fintype Y] in
/-- The cutback of the scalar program is taken per occurrence,
before taking its maximum with the terminal allowance. -/
theorem cutbackPrice_comp_order :
    PriceChange.cutbackPrice η (fun j => p (e j)) (fun j => s (e j)) (fun j => b (e j))
        (fun j => χ (e j)) φ n i last =
      PriceChange.cutbackPrice η p s b χ φ n i last := by
  unfold PriceChange.cutbackPrice PriceChange.arithmeticPrice PriceChange.GroupBudget.price
  exact congrArg₂ GrowthBudget.merge (sup_comp_order e (fun j =>
    ((p j).chartBudget η (b j) φ n i).rename (Function.Embedding.refl _) depth))
    (congrArg (fun x => GrowthBudget.merge x last) (sup_comp_order e (fun j =>
      ((s j).scalarBudget φ n i ((s j).P.cutback (s j).d)).rename (χ j) depth)))

set_option maxHeartbeats 400000 in
/-- Apply the same change of alphabet to the two programs, all
terminal schedules, and the receipt's projection onto occurrences.
The equality includes both output directions on the original grid. -/
theorem arithmeticResetBanks_reindex (ord : Fin N ≃ A' × Fin P)
    (entries : ∀ f, e (ord f).1 = (order f).1)
    (windows : ∀ f, (ord f).2 = (order f).2) :
    arithmeticResetBanks η (fun j => p (e j)) (fun j => s (e j)) n M P d
      (fun j => hm (e j)) (fun j => hm' (e j)) fit F q hc K hz
      (fun j => D (e j)) (fun j => hw (e j)) i (fun j => b (e j)) (fun j => χ (e j)) φ
      (fun j => u (e j)) S last slot wind shift ord (fun j => ρ (e j)) =
    arithmeticResetBanks η p s n M P d hm hm' fit F q hc K hz D hw i b χ φ u
      S last slot wind shift order ρ := by
  rw [arithmeticResetBanks_assemble, arithmeticResetBanks_assemble,
    cutbackPrice_comp_order η p s n i b χ φ last e]
  apply congrArg
  funext f
  dsimp only
  rw [entries f, windows f]

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
