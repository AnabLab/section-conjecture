import SectionConjecture.LogBound.PriceChange.ArithmeticMoving
import SectionConjecture.LogBound.PriceChange.PointSlope

/-!
# One moving slope allowance across an indexed family of charts

Trchoice 34–72. At a fixed axis a single majorant on all relevant
wire coefficients pays the full list, including repeated visits.
The charts may have different prescribed branches and embeddings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux Arith
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates MovingGates PriceChange
open CompositeHeights (Airy)
open scoped Grid Alphabet Classical

local instance movingMarksSky : InterpolationSystem := recovery.sky

variable {K : Type} [Field K] [NumberField K]
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J α : ℝ} {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq Y]
    (p : A → Moving ι k J α) (η : ℝ) (q : ∀ x, (p x).Chart Y)
    (φ : K →+* qbar) (n i : ℕ) (e : Y → ℕ+)

set_option linter.unusedSectionVars false in
/-- The charge only sees preimages of this axis and places where
the input is used. There is no factor counting marks or wires. -/
theorem chartBudget_marks (y : Y) (P : Airy qbar)
    (h : ∀ x j z, (q x).wire j z = y → ∀ v : Emb qbar,
      z ∉ ((p x).r j).zeroSlots v.base → ((p x).r j).v.s v ≤ P v) :
    (Finset.univ.sup fun x =>
      ((p x).chartBudget η (q x) φ n i).rename (Function.Embedding.refl _) e).slope y ≤
        Emb.mean qbar P.val := by
  refine slope_sup_le_airy _ y φ (fun _ => P.press φ) P (fun x b σ => ?_)
    fun _ ξ => P.press_le φ ξ
  rw [GrowthBudget.rename_h, show y = Function.Embedding.refl Y y from rfl, pad_apply,
    chartBudget, Chart.budget, GrowthBudget.dilate_h]
  refine (h_sup_le_airy _ y (fun _ => P.press φ) (fun j c τ => ?_) b σ).trans
    (airyMax_le _ _ ((P.press φ).nonneg _) fun _ => le_rfl)
  rw [Chart.renamed, GrowthBudget.rename_h]
  by_cases hy : y ∈ Set.range ((q x).wire j)
  · obtain ⟨z, rfl⟩ := hy
    rw [pad_apply]
    exact ((p x).r j).wireBudget_h_le φ _ z P (h x j z rfl) c τ
  · rw [pad_off _ _ hy]
    exact (P.press φ).nonneg _

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
