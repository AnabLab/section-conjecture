import SectionConjecture.LogBound.OperandCosts.TerminalPoles
import SectionConjecture.LogBound.PriceChange.GroupBudget
import SectionConjecture.LogBound.PriceChange.TerminalRun

/-!
# The terminal allowance with a pure time part

Trchoice 65–107 and Proof-InternalSpecialization §8. Take one supremum for
the ramp and a separate supremum for the pure time transports. This keeps
the pure time summand available for the lead local estimate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Arith
open ScalarGates

variable {I J K : Type} [Fintype I] [Field K] [NumberField K] {e : J → ℕ+}
    (r w : I → GrowthBudget K e)

/-- The same two parts for the whole family of terminal gates. -/
def splitLast : GrowthBudget K e :=
  (Finset.univ.sup r).merge (Finset.univ.sup w)

/-- Merge all the gates of the moving part first and leave the pure time
part as an explicit summand, as required by `HProgram.LeadNumbers.budget`. -/
theorem splitLast_price {A : Type} [Fintype A] (moving seed : A → GrowthBudget K e) :
    GroupBudget.price moving seed (splitLast r w) =
      (GroupBudget.price moving seed (Finset.univ.sup r)).merge (Finset.univ.sup w) := by
  simp only [GroupBudget.price, splitLast, GrowthBudget.merge_assoc]

variable {p : Nat.Primes} {σ : K →+* completedAt (some p)} {t : J} {D : ℕ} {n C : ℝ}

/-- A uniform pure time certificate is preserved by the supremum.
The empty family has zero price. -/
theorem splitLast_time (hn : 0 ≤ n) (hC : 0 ≤ C)
    (hw : ∀ a, TimeCost σ t D n C (w a)) :
    TimeCost σ t D n C (Finset.univ.sup w) := by
  classical
  suffices ∀ s : Finset I, TimeCost σ t D n C (s.sup w) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, GrowthBudget.bot_eq_zero]
    refine ⟨fun _ _ => rfl, rfl, ?_, ?_⟩
    · rw [GrowthBudget.zero_m, Pi.zero_apply, Int.cast_zero]
      positivity
    · rw [GrowthBudget.zero_b, Pi.zero_apply, Pi.zero_apply]
      positivity
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    have h := hw a
    refine ⟨fun l hl => ?_, ?_, ?_, ?_⟩
    · rw [GrowthBudget.sup_m, Pi.sup_apply, h.regular l hl, ih.regular l hl, sup_idem]
    · rw [GrowthBudget.sup_h, Pi.sup_apply, Pi.sup_apply, h.slope, ih.slope, sup_idem]
    · rw [GrowthBudget.sup_m, Pi.sup_apply]
      rcases le_total ((w a).m t) ((s.sup w).m t) with hle | hle
      · rw [sup_eq_right.mpr hle]
        exact ih.pole
      · rw [sup_eq_left.mpr hle]
        exact h.pole
    · rw [GrowthBudget.sup_b, Pi.sup_apply, Pi.sup_apply]
      exact sup_le h.offset ih.offset

variable [Fintype J]

/-- Each unpadded transport was paid at its own price. The common
split price can be used directly with `Columns.Charts.issuedLast_paid`. -/
theorem splitLast_carries {X : Type} [Fintype X] [DecidableEq X]
    (u : I → Piece K e X) (hu : ∀ a, (u a).cost.Carries (u a).unit)
    (hc : ∀ a, (u a).cost ≤ (r a).merge (w a)) :
    ∀ a, (splitLast r w).Carries (u a).unit :=
  fun a => (hu a).up ((hc a).trans (GrowthBudget.merge_mono
    (Finset.le_sup (f := r) (Finset.mem_univ a))
    (Finset.le_sup (f := w) (Finset.mem_univ a))))

/-- The same calendar controls both the ordinary ramp and the pole of
the pure time transports. The bound uses the actual time depth. -/
theorem splitLast_cap [DecidableEq J] (x y : J) {κ : ℝ} {N b j : ℕ}
    (cal : PriceBounds.SharedOrders κ N) (hk : 2 ≤ κ) (hb : cal.start ≤ b)
    (W : J → ℝ) (hW : 0 ≤ W) (hn : 0 ≤ n) (hC : 0 ≤ C)
    (hr : ∀ a, (r a).m ≤ axes e x y (1 + 3 * ScalarSteps.Calendar.width cal j b))
    (hw : ∀ a, TimeCost σ t (ScalarSteps.Calendar.width cal j b) n C (w a)) :
    tick b * (5 * (splitLast r w).pit W) ≤
      signal κ j * (60 * (W x + W y + n * W t) / κ ^ 9) := by
  have hr' := (ramp_common (X := fun _ : I => Unit)
    (u := fun _ => (1 : Air J K Unit)) (ScalarSteps.Calendar.width cal j b) x y r hr
    (fun a => (r a).carries_one)).2 W hW
  have hw' := OperandCosts.timeCost_pit_le (splitLast_time w hn hC hw) W le_rfl (hW t)
  let a := cal.base b hb j
  rw [ScalarSteps.Calendar.width, dite_eq_left hb] at hr' hw'
  push_cast at hr' hw'
  have hk' : 0 < κ := by linarith
  have hsig := signal_pos (one_lt_two.trans_le hk) j
  have htr := a.taylor_upper
  rw [PriceBounds.temperature, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at htr
  have hs : (√2 : ℝ) ^ 3 ≤ 3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hc : tick b * (2 : ℝ) ^ a.taylor ≤ 3 * signal κ j / κ ^ 9 := by
    refine htr.trans ?_
    calc
      _ = (√2) ^ 3 * signal κ j / κ ^ 9 := by rw [signal, pow_add]; ring
      _ ≤ _ := by gcongr
  let A := W x + W y + n * W t
  have hxy := add_nonneg (hW x) (hW y)
  have htime := mul_nonneg hn (hW t)
  have hA : 0 ≤ A := add_nonneg hxy htime
  have h1 : (1 : ℝ) ≤ 2 ^ a.taylor := one_le_pow₀ (by norm_num)
  have hu : (splitLast r w).pit W ≤ 4 * (2 : ℝ) ^ a.taylor * A := by
    rw [splitLast, MergedBudgets.pit_merge, show A = W x + W y + n * W t from rfl,
      mul_add _ (W x + W y)]
    apply add_le_add
    · exact hr'.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) hxy)
    · rw [mul_assoc n, mul_left_comm n] at hw'
      exact hw'.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) htime)
  have ht := tick_pos b
  calc
    _ ≤ tick b * (5 * (4 * (2 : ℝ) ^ a.taylor * A)) := by gcongr
    _ = (tick b * (2 : ℝ) ^ a.taylor) * (20 * A) := by ring
    _ ≤ (3 * signal κ j / κ ^ 9) * (20 * A) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) hA)
    _ = _ := by dsimp [A]; ring

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
