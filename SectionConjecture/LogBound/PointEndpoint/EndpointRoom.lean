import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Simultaneous room for the two endpoint estimates

The degree of the graph truncation grows quadratically. Its logarithmic
price is smaller than the time depth, uniformly in the allowed time
exponent, and fits in a fixed extra multiple of the deep scale.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointEndpoint

open Real Filter

private theorem log_truncation {k : ℝ} (hk : 3 ≤ k) :
    log ((⌊k ^ 2⌋₊ : ℝ) + 2) ≤ 3 * log k := by
  have hk₁ : 1 ≤ k := by linarith only [hk]
  have h : (⌊k ^ 2⌋₊ : ℝ) + 2 ≤ k ^ 3 := by
    have h₁ := Nat.floor_le (sq_nonneg k)
    have h₂ := mul_le_mul_of_nonneg_right hk (sq_nonneg k)
    have h₃ : 1 ≤ k ^ 2 := one_le_pow₀ hk₁
    linarith only [h₁, h₂, h₃]
  exact (log_le_log (by positivity) h).trans_eq (by rw [log_pow]; norm_num)

private theorem eventual_log_truncation {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (A : ℝ) :
    ∀ᶠ k : ℝ in atTop, A + log ((⌊k ^ 2⌋₊ : ℝ) + 2) < c * k ^ b := by
  have grow := (tendsto_rpow_atTop hb).const_mul_atTop (half_pos hc)
  have logBound := (isLittleO_log_rpow_atTop hb).const_mul_left (3 : ℝ)
  filter_upwards [grow.eventually (eventually_gt_atTop A), logBound.bound (half_pos hc),
    eventually_ge_atTop 3] with k hA hL hk
  have h : 3 * log k ≤ c / 2 * k ^ b := by
    refine (le_abs_self _).trans ?_
    have hp : 0 < k := by linarith only [hk]
    simpa only [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hp b)] using hL
  change A < c / 2 * k ^ b at hA
  linarith only [hA, h, log_truncation hk]

theorem endpoint_room {b c C B : ℝ} (hb : 0 < b) (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (rate radius : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ a : ℝ, b ≤ a →
      let S := rate + (B + log ((⌊k ^ 2⌋₊ : ℝ) + 2))
      radius ≤ c * k ^ a ∧ S < c * k ^ a ∧ 0 < (C + 1) * k + B ∧
      (C + 1) * k + B + S ≤ (C + 3) * k ∧ C * k + B + B ≤ (C + 3) * k := by
  have grow := (tendsto_rpow_atTop hb).const_mul_atTop hc
  filter_upwards [grow.eventually (eventually_ge_atTop radius), eventually_ge_atTop 1,
    eventually_ge_atTop B, eventual_log_truncation hb hc (rate + B),
    eventual_log_truncation zero_lt_one zero_lt_one (rate + B)] with k hr hk hB' hS hS'
  intro a ha S
  have inc := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hk ha) hc.le
  have h : S < k := by
    rw [rpow_one, one_mul] at hS'
    exact (add_assoc _ _ _).symm.trans_lt hS'
  refine ⟨hr.trans inc, ((add_assoc _ _ _).symm.trans_lt hS).trans_le inc, ?_, ?_, ?_⟩
  · have : 0 < k := zero_lt_one.trans_le hk
    positivity
  · linarith only [h, hB']
  · linarith only [hB', hk]

end SectionConjecture.LogBound.PointEndpoint
