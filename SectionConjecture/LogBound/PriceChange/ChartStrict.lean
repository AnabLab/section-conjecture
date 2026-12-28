import SectionConjecture.LogBound.PriceChange.ArithmeticMoving

/-!
# Strict local radii on a moving chart

Trmean 190–268, Lemma 22.4 (addendum, Proposition 42).
Test the active embedding of each wire only on the
slots that it uses. The moving chart can reuse slots across many wires.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Arith Schanuel Presentation
open scoped Classical

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J ε : ℝ} {Y K : Type} [Field K] [NumberField K]
    {v : Moving ι k J ε}

/-- Strict bounds at one place survive renaming, taking the maximum
over all occurrences and the dilation for the number of factors. -/
theorem Chart.local_strict (q : v.Chart Y) (φ : K →+* qbar)
    (η : ℝ) (n i : ℕ) (p : Option Nat.Primes) (τ : qbar →+* completedAt p)
    (S : Y → ℝ) (hS : ∀ y, 0 < S y)
    (h : ∀ j x, (v.r j).v.s (Emb.ofCompleted p τ) < S (q.wire j x)) :
    ∀ y, (v.chartBudget η q φ n i).h p (τ.comp φ) y < S y := by
  intro y
  simp only [chartBudget, Chart.budget, GrowthBudget.dilate_h]
  generalize (Finset.univ : Finset (B × Fin v.N)) = t
  induction t using Finset.induction_on with
  | empty => exact hS y
  | insert j t _ ih =>
    simp only [Finset.sup_insert, GrowthBudget.sup_h, Pi.sup_apply]
    refine max_lt ?_ ih
    rw [Chart.renamed, GrowthBudget.rename_h]
    by_cases hy : y ∈ Set.range (q.wire j)
    · obtain ⟨x, rfl⟩ := hy
      rw [pad_apply]
      change (if x ∈ (v.r j).zeroSlots p then (0 : ℝ)
        else (v.r j).v.s.press φ (Emb.ofCompleted p (τ.comp φ))) < S (q.wire j x)
      split
      · exact hS _
      · exact lt_of_le_of_lt ((v.r j).v.s.press_le_comp φ τ) (h j x)
    · rw [pad_off _ _ hy]
      exact hS y

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
