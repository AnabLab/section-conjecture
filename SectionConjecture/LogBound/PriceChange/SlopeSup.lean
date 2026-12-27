import SectionConjecture.LogBound.MarkedCatalogue.FixedOffsets
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Rename

/-!
# Slopes after sharing variables

Trsync 35–49 and trchoice 34–72. At a shared variable the maximum is
taken locally, before averaging. The resulting slope can be paid with
the sum of the individual allowances. Dilation of a tensor pile keeps
the slopes unchanged, including for an empty pile.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open scoped Classical BigOperators

variable {I J L K : Type} [Field K] [NumberField K] {e : L → ℕ+} {d : J → ℕ+}

/-- The different embeddings need not choose the same maximizing wire. -/
theorem slope_sup_le_sum [Fintype I] (w : I → GrowthBudget K e) (l : L) :
    (Finset.univ.sup w).slope l ≤ ∑ i, (w i).slope l := by
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty =>
    change (0 : GrowthBudget K e).slope l ≤ _
    simp [GrowthBudget.slope]
  | insert i t hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (FullRows.slope_merge_le (w i) (t.sup w) l).trans (add_le_add le_rfl ih)

theorem slope_dilate (w : GrowthBudget K e) (n : ℕ) (l : L) :
    (w.dilate n).slope l = w.slope l := rfl

theorem slope_rename (w : GrowthBudget K d) (f : J ↪ L) (e : L → ℕ+) (j : J) :
    (w.rename f e).slope (f j) = w.slope j := by
  simp only [GrowthBudget.slope, GrowthBudget.rename_h, pad_apply]

theorem slope_rename_off (w : GrowthBudget K d) (f : J ↪ L) (e : L → ℕ+) {l : L}
    (hl : l ∉ Set.range f) :
    (w.rename f e).slope l = 0 := by
  simp [GrowthBudget.slope, pad_off _ _ hl]

theorem slope_rename_le (w : GrowthBudget K d) (f : J ↪ L) (e : L → ℕ+) {C : ℝ}
    (hc : 0 ≤ C) (hw : ∀ j, w.slope j ≤ C) (l : L) :
    (w.rename f e).slope l ≤ C := by
  by_cases hl : l ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hl
    rw [slope_rename]
    exact hw j
  · rwa [slope_rename_off w f e hl]

end
end SectionConjecture.LogBound.PriceChange
