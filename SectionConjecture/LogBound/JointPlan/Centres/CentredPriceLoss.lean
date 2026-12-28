import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the price of a translated frame

The exponent of the polynomial is fixed once the order of the jet is
fixed. The displacement exponent can vary independently of the scale.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open Real Filter

private theorem eventual_power_absorption (n : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ k : ℝ in atTop, k ^ n ≤ exp (k ^ u) := by
  have h := (isLittleO_log_rpow_atTop hu).const_mul_left (n : ℝ)
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1), eventually_gt_atTop 0] with k b hk
  rw [← log_le_iff_le_exp (pow_pos hk n), log_pow]
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hk u), one_mul] using b

theorem eventual_centred_price (N m : ℕ) (C : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ k : ℝ in atTop,
      C * (((N : ℝ) + 1) * (1 + 2 * k ^ 2)) ^ m ≤ exp (k ^ u) := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop C,
    eventually_ge_atTop ((N : ℝ) + 1), eventual_power_absorption (1 + 4 * m) hu]
    with k hk hc hn he
  have hk₁ : 1 ≤ k := by linarith only [hk]
  have hk₀ : 0 ≤ k := zero_le_one.trans hk₁
  have hy : 1 + 2 * k ^ 2 ≤ k ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hk (sq_nonneg k)
    linarith only [h, show (1 : ℝ) ≤ k ^ 2 from one_le_pow₀ hk₁]
  have hp : ((N : ℝ) + 1) * (1 + 2 * k ^ 2) ≤ k ^ 4 := by
    refine (mul_le_mul hn hy (by positivity) hk₀).trans_eq ?_
    ring
  refine le_trans ?_ he
  rw [pow_add, pow_one, pow_mul]
  exact mul_le_mul hc (pow_le_pow_left₀ (by positivity) hp m) (by positivity) hk₀

theorem eventual_centred_loss (N m L : ℕ) (M : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ k : ℝ in atTop, ∀ E : ℝ,
      let cost := (((N : ℝ) + 1) * (1 + 2 * k ^ 2)) ^ m
      L * (cost * ((max 1 M + 1) * exp (-E + k ^ u))) +
        (m : ℝ) * exp (-E) * cost ≤ exp (-E + 2 * k ^ u) := by
  filter_upwards [eventually_gt_atTop 0,
    eventual_centred_price N m (L * (max 1 M + 1) + (m : ℝ)) hu] with k hk hp
  intro E cost
  have he : exp (-E) ≤ exp (-E + k ^ u) :=
    exp_le_exp.mpr (le_add_of_nonneg_right (rpow_pos_of_pos hk u).le)
  have hc : 0 ≤ cost := by unfold cost; positivity
  refine (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)) hc)).trans ?_
  calc
    _ = (L * (max 1 M + 1) + (m : ℝ)) * cost * exp (-E + k ^ u) := by ring
    _ ≤ exp (k ^ u) * exp (-E + k ^ u) := mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ = exp (-E + 2 * k ^ u) := by rw [← exp_add]; congr 1; ring

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
