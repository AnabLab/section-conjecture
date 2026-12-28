import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Press
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Delta

/-!
# One slope bound for a family of marked gates

Trchoice 34–65. Take the finite maximum before averaging over
places. If all profiles are bounded by a common function upstairs,
this pays for their supremum once, independent of the family size.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds.HodgeBounds.CompositeHeights (Airy)
open scoped Classical BigOperators

variable {I K : Type} [Field K]

private def maxOn (W : I → Airy K) (t : Finset I) : Airy K where
  val ξ := t.fold max 0 fun i => W i ξ
  nonneg ξ := by
    induction t using Finset.induction_on with
    | empty => exact le_rfl
    | insert i t hi ih =>
      rw [Finset.fold_insert hi]
      exact le_max_of_le_right ih
  light := by
    induction t using Finset.induction_on with
    | empty => exact Emb.light_zero
    | insert i t hi ih =>
      simp only [Finset.fold_insert hi]
      exact (W i).light.max ih

variable [Fintype I]

/-- Pointwise maximum with value zero for an empty family. -/
def airyMax (W : I → Airy K) : Airy K := maxOn W Finset.univ

theorem airyMax_le (W : I → Airy K) (ξ : Emb K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, W i ξ ≤ r) : airyMax W ξ ≤ r := by
  suffices ∀ t : Finset I, maxOn W t ξ ≤ r from this _
  intro t
  induction t using Finset.induction_on with
  | empty => exact hr
  | insert i t hi ih =>
    simp only [maxOn, Finset.fold_insert hi]
    exact max_le (h i) ih

variable {L : Type} [NumberField K] {e : L → ℕ+}

/-- Keep the pointwise inequality for use in iterated suprema. -/
theorem h_sup_le_airy (w : I → GrowthBudget K e) (l : L) (W : I → Airy K)
    (hw : ∀ i v σ, (w i).h v σ l ≤ W i (Emb.ofCompleted v σ))
    (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    (Finset.univ.sup w).h v σ l ≤ airyMax W (Emb.ofCompleted v σ) := by
  suffices ∀ t : Finset I, (t.sup w).h v σ l ≤ maxOn W t (Emb.ofCompleted v σ) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => exact le_rfl
  | insert i t hi ih =>
    simp only [Finset.sup_insert, GrowthBudget.sup_h, Pi.sup_apply, maxOn, Finset.fold_insert hi]
    exact max_le_max (hw i v σ) ih

/-- A common majorant over the algebraic numbers controls the entire
supremum over any chosen number field, without a multiplicity factor. -/
theorem slope_sup_le_airy (w : I → GrowthBudget K e) (l : L) (φ : K →+* qbar)
    (W : I → Airy K) (A : Airy qbar)
    (hw : ∀ i v σ, (w i).h v σ l ≤ W i (Emb.ofCompleted v σ))
    (hW : ∀ i (ξ : Emb qbar), W i (ξ.comap φ) ≤ A ξ) :
    (Finset.univ.sup w).slope l ≤ Emb.mean qbar A.val := by
  have h : Emb.mean K (airyMax W).val ≤ Emb.mean qbar A.val := by
    rw [← Emb.mean_comap φ (airyMax W).light]
    exact Emb.mean_mono ((airyMax W).light.comap φ) A.light
      fun ξ => airyMax_le W _ (A.nonneg ξ) fun i => hW i ξ
  refine le_trans ?_ h
  rw [← (airyMax W).total.tsum_eq]
  exact ((Finset.univ.sup w).h_summable l).tsum_le_tsum
    (fun v => Finset.expect_le_expect fun σ _ => h_sup_le_airy w l W hw v σ)
    (airyMax W).total.summable

end
end SectionConjecture.LogBound.PriceChange
