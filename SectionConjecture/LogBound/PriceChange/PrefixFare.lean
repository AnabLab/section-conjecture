import SectionConjecture.LogBound.PriceChange.RampBudget
import SectionConjecture.LogBound.PriceChange.SlopeSup
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate

/-!
# Pay one majorant for the pure steps before the ordinary ramp

Trchoice 61–88, trwindow 316–335 and pojunction 155–164. The
displacement slopes are common to all coordinates. A variable
root contributes at most one more unit at the complex place.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open scoped BigOperators

/-- Pool the actual pure gates. Count the coordinates in the offset
only. The axes and slope bounds hold for the entire maximum. -/
theorem prefix_fare {I L K : Type} [Fintype I] [DecidableEq L] [Field K] [NumberField K]
    {e : L → ℕ+} (w : I → GrowthBudget K e)
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {R : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (R j))
    (x t : L) (D : ℕ) {κ : ℝ} (hk : 2 ≤ κ)
    (hm : ∀ i, (w i).m ≤ axes e x t (1 + 3 * D))
    (hh : ∀ i v σ l, (w i).h v σ l ≤ ρ v σ l + infinity v)
    (hb : ∀ i, (w i).offset ≤ 70 * ((1 + (D : ℝ)) * κ)) :
    let regular := Finset.univ.sup w
    regular.m ≤ axes e x t (1 + 3 * D) ∧
      (∀ l, regular.slope l ≤ R l + 1) ∧
      regular.offset ≤ 70 * (Fintype.card I + 1 : ℝ) * ((1 + (D : ℝ)) * κ) := by
  classical
  intro regular
  have hs : ∀ u : Finset I, (u.sup w).m ≤ axes e x t (1 + 3 * D) ∧
      (∀ v σ l, (u.sup w).h v σ l ≤ ρ v σ l + infinity v) ∧
      (u.sup w).offset ≤ ∑ i ∈ u, (w i).offset := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, GrowthBudget.bot_eq_zero, Finset.sum_empty]
      refine ⟨?_, fun v σ l => ?_, ?_⟩
      · exact add_nonneg (Pi.single_nonneg.mpr (by positivity))
          (Pi.single_nonneg.mpr (by positivity))
      · exact add_nonneg ((hρ l).nonneg v σ) (infinity_nonneg v)
      · simp [GrowthBudget.offset]
    | insert i u hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      refine ⟨sup_le (hm i) ih.1, fun v σ l => sup_le (hh i v σ l) (ih.2.1 v σ l), ?_⟩
      have hle : (w i ⊔ u.sup w).offset ≤ ((w i).merge (u.sup w)).offset := by
        refine (w i ⊔ u.sup w).b_summable.tsum_le_tsum (fun v => ?_)
          ((w i).merge (u.sup w)).b_summable
        refine Finset.expect_le_expect fun σ _ => ?_
        exact sup_le (le_add_of_nonneg_right ((u.sup w).b_nonneg v σ))
          (le_add_of_nonneg_left ((w i).b_nonneg v σ))
      rw [FullRows.offset_merge] at hle
      exact hle.trans (add_le_add le_rfl ih.2.2)
  obtain ⟨h₁, h₂, h₃⟩ := hs Finset.univ
  refine ⟨h₁, fun l => ?_, ?_⟩
  · exact (((hρ l).add (LocalEstimates.Facet.rate_infinity K)).weaken
      (fun v σ => regular.h_nonneg v σ l) (fun v σ => h₂ v σ l)).total
  · have hX : 0 ≤ (1 + (D : ℝ)) * κ := by positivity
    refine h₃.trans ((Finset.sum_le_sum fun i _ => hb i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith

end SectionConjecture.LogBound.PriceChange.TerminalBudget
