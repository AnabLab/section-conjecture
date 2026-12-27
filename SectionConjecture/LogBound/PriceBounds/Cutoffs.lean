import SectionConjecture.LogBound.PriceBounds.Orders
import SectionConjecture.LogBound.Flags.Amplitude

/-!
# Both cutoffs at the paired replica count

§23.4 (trmark 296–298), §23.8 (trchoice 70–72) and Proof-InternalSpecialization §8.
At test exponent m the physical temperature uses m+3. The moving order rounds
up, the Taylor order down. The inequalities hold at every replica once the cloud
index is sufficiently large for the finite amplitude list of this packet.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Flags

variable {k ε g : ℝ} {m b : ℕ}

private theorem ceil_pow {x : ℝ} (hx : 1 ≤ x) :
    ∃ j : ℕ, x ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < 2 * x := by
  obtain ⟨j, hj, h⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  rcases hj.eq_or_lt with he | hl
  · exact ⟨j, he.ge, by linarith⟩
  exact ⟨j + 1, h.le, by rw [pow_succ]; linarith⟩

theorem paired_temperature (b m : ℕ) :
    temperature b m = 2 * √2 * temperature b (m + 3) := by
  have he : (√2 : ℝ) ^ 3 = 2 * √2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold temperature
  rw [pow_add, he]
  field_simp

/-- The two dyadic orders of the actual gates. The lower bounds ensure the
orders grow with the raw index even before their upper bounds are used. -/
structure Cutoffs (k ε : ℝ) (b m : ℕ) where
  moving : ℕ
  taylor : ℕ
  lower : ε * √(Real.log k) ≤ temperature b (m + 3) * (2 : ℝ) ^ moving
  upper : temperature b (m + 3) * (2 : ℝ) ^ moving < 2 * (ε * √(Real.log k))
  taylor_lower : k * √(Real.log k) / k ^ 9 <
    2 * (temperature b (m + 3) * (2 : ℝ) ^ taylor)
  taylor_upper : temperature b (m + 3) * (2 : ℝ) ^ taylor ≤ k * √(Real.log k) / k ^ 9

theorem cutoffs (hk : 2 ≤ k) (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ m, Nonempty (Cutoffs k ε b m) := by
  have hl : 0 < Real.log k := Real.log_pos (by linarith)
  have hp : 0 < k := by linarith
  let D := ε * √(Real.log k)
  let T := k * √(Real.log k) / k ^ 9
  have hd : 0 < D := by unfold D; positivity
  have ht : 0 < T := by unfold T; positivity
  filter_upwards [tick_tendsto.eventually_le_const hd, tick_tendsto.eventually_le_const ht]
    with b hb hb' m
  let c := temperature b (m + 3)
  have hc : 0 < c := div_pos (tick_pos b) (by positivity)
  have hcb : c ≤ tick b :=
    div_le_self (tick_pos b).le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ √2))
  obtain ⟨j, hj, hj'⟩ := ceil_pow ((one_le_div hc).mpr (hcb.trans hb))
  obtain ⟨r, hr, hr'⟩ := exists_nat_pow_near
    ((one_le_div hc).mpr (hcb.trans hb')) (by norm_num : (1 : ℝ) < 2)
  rw [← mul_div_assoc, lt_div_iff₀ hc] at hj'
  rw [pow_succ, div_lt_iff₀ hc] at hr'
  refine ⟨⟨j, r, ?_, ?_, ?_, ?_⟩⟩
  · exact (div_le_iff₀ hc).mp hj |>.trans_eq (mul_comm _ _)
  · exact (mul_comm _ _).trans_lt hj'
  · exact hr'.trans_eq (by unfold c; ring)
  · exact (mul_comm _ _).trans_le ((le_div_iff₀ hc).mp hr)

namespace Cutoffs

variable (a : Cutoffs k ε b m)

theorem motion :
    temperature b m * (2 : ℝ) ^ a.moving ≤ 2 * (2 * √2 * ε) * √(Real.log k) := by
  rw [paired_temperature, mul_assoc]
  exact (mul_le_mul_of_nonneg_left a.upper.le (by positivity : (0 : ℝ) ≤ 2 * √2)).trans_eq
    (by ring)

theorem degree (hk : 2 ≤ k) (hg : 1 ≤ g) :
    temperature b m * (2 : ℝ) ^ a.taylor ≤ 5 * g * (k * √(Real.log k)) / k ^ 9 := by
  have hp : 0 < k := by linarith
  have hg' : 2 * (√2 : ℝ) ≤ 5 * g := by
    have : (√2 : ℝ) ≤ 2 := by norm_num
    linarith
  rw [paired_temperature, mul_assoc, mul_div_assoc]
  exact mul_le_mul hg' a.taylor_upper (by unfold temperature; have := tick_pos b; positivity)
    (by linarith)

/-- Feed the actual moving and Taylor orders to the price estimates in the
unpaired units of the signed test. -/
theorem orders (hk : 2 ≤ k) (hg : 1 ≤ g) (hε : 2 * √2 * ε ≤ 1) :
    Orders k b m ((2 : ℝ) ^ a.moving) ((2 : ℝ) ^ a.taylor) (5 * g) :=
  Orders.of_raw hk (by linarith) (by positivity) (one_le_pow₀ (by norm_num))
    hε a.motion (a.degree hk hg)

end Cutoffs

/-- The second dyadic level already pays for passing from the paired count to
the unpaired temperature. A mere upper bound of one on the amplitude would
not give the required inequality. -/
theorem dyadic_paired_le {r : ℕ} (hr : 2 ≤ r) : 2 * √2 * Amplitude.dyadic r ≤ 1 := by
  rw [Amplitude.dyadic, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ r),
    one_mul]
  have hy : (√2 : ℝ) ≤ 2 := by norm_num
  exact (show 2 * √2 ≤ (2 : ℝ) ^ 2 by linarith).trans
    (pow_le_pow_right₀ (by norm_num) hr)

/-- One start for a fixed finite list of dyadic amplitudes. A separate start can
be chosen for each replica if the list of amplitudes varies with the replica. -/
theorem cutoffs_for_list {A : Type} [Finite A] (r : A → ℕ) (hk : 2 ≤ k)
    (hr : ∀ a, 2 ≤ r a) :
    ∀ᶠ b in atTop, ∀ m, ∀ a, ∃ t : Cutoffs k (Amplitude.dyadic (r a)) b m,
      ∀ g : ℝ, 1 ≤ g → Orders k b m ((2 : ℝ) ^ t.moving) ((2 : ℝ) ^ t.taylor) (5 * g) := by
  have h : ∀ᶠ b in atTop, ∀ a m, Nonempty (Cutoffs k (Amplitude.dyadic (r a)) b m) :=
    eventually_all.mpr fun a => cutoffs hk (by unfold Amplitude.dyadic; positivity)
  filter_upwards [h] with b hb m a
  obtain ⟨t⟩ := hb a m
  exact ⟨t, fun _ hg => t.orders hk hg (dyadic_paired_le (hr a))⟩

end
end SectionConjecture.LogBound.PriceBounds
