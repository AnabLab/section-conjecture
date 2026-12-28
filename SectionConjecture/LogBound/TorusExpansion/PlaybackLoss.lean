import SectionConjecture.LogBound.TorusExpansion.PlaybackBudget

/-!
# Combining the two errors in a scalar column

The finite time corrections first pass through the ramp and the finite
jet sum. Inverting the logarithmic change and multiplying by the fixed
scale are the last two losses on that branch. The polylogarithm tail is
added only after these operations. A fixed power of the logarithmic
point bound then pays for the matrix comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open Filter Real Scales PriceBounds
open OAI.NumberTheory.Transcendence Arith VolumeComparison

/-- Accuracy in the ordinary jet, before changing variables. -/
def ordinaryError (B : Band) (k : ℝ) := exp k * (exp k * playbackError B k)

/-- Accuracy of each scalar or polynomial entry before the matrix estimate. -/
def columnError (B : Band) (k : ℝ) := exp (5 * k) * playbackError B k

theorem ordinaryError_nonneg (B : Band) (k : ℝ) : 0 ≤ ordinaryError B k := by
  unfold ordinaryError playbackError
  positivity

theorem columnError_nonneg (B : Band) (k : ℝ) : 0 ≤ columnError B k := by
  unfold columnError playbackError
  positivity

private theorem fixed_le_exp (C : ℝ) : ∀ᶠ k : ℝ in atTop, C ≤ exp k := by
  filter_upwards [eventually_ge_atTop C] with k hk
  exact hk.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp k))

/-- The number of retained jet entries is fixed before selecting a sample. -/
theorem eventually_ordinaryError (B : Band) (J : ℕ) :
    ∀ᶠ k : ℝ in atTop, J * (exp k * playbackError B k) ≤ ordinaryError B k := by
  filter_upwards [fixed_le_exp J] with k hk
  exact mul_le_mul_of_nonneg_right hk (mul_nonneg (exp_pos _).le (exp_pos _).le)

/-- The fixed clearing scale may depend on the field and order, but
the first summand only needs a bound on the product of its two prices. -/
theorem eventually_columnError (B : Band) (L : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ {w t d : ℝ}, 0 ≤ d → w * t ≤ exp k → d ≤ playbackError B k →
      w * (t * d) + L * (exp k * ordinaryError B k) ≤ columnError B k := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), fixed_le_exp L] with k hk hL
  intro w t d hd price small
  have he : 0 ≤ playbackError B k := (exp_pos _).le
  have first : w * (t * d) ≤ exp (4 * k) * playbackError B k := by
    rw [← mul_assoc]
    exact mul_le_mul (price.trans (exp_le_exp.mpr (by linarith))) small hd (exp_pos _).le
  have second : L * (exp k * ordinaryError B k) ≤ exp (4 * k) * playbackError B k := by
    refine (mul_le_mul_of_nonneg_right hL
      (mul_nonneg (exp_pos _).le (ordinaryError_nonneg B k))).trans_eq ?_
    unfold ordinaryError
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, ← exp_add]
    ring_nf
  have two : 2 ≤ exp k := (by linarith : (2 : ℝ) ≤ k + 1).trans (add_one_le_exp k)
  refine (add_le_add first second).trans ?_
  rw [← two_mul, columnError, show 5 * k = k + 4 * k by ring, exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_right two (mul_nonneg (exp_pos _).le he)

private theorem matrix_multiplier {k : ℝ} (hk : 1 ≤ k) (N : ℕ) :
    (k ^ 2 + 1) ^ N ≤ exp (N * (2 * k)) := by
  rw [exp_nat_mul, two_mul, exp_add]
  apply pow_le_pow_left₀ (by positivity)
  have h : (k + 1) * (k + 1) ≤ exp k * exp k :=
    mul_self_le_mul_self (by linarith) (add_one_le_exp k)
  linarith

/-- A fixed power of the matrix price leaves any strictly smaller
positive excess over the linear exponent available to the receiver. -/
theorem eventually_matrix_error (B : Band) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (small : ε < B.lower / 5) :
    ∀ᶠ k : ℝ in atTop, (k ^ 2 + 1) ^ N * columnError B k ≤ exp (-(k ^ (1 + ε))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_mul_rpow_lt (show 1 + ε < 1 + B.lower / 5 by linarith) (2 * N + 6)]
    with k hk gain
  have linear : k ≤ k ^ (1 + ε) := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hk (show 1 ≤ 1 + ε by linarith)
  refine (mul_le_mul_of_nonneg_right (matrix_multiplier hk N) (columnError_nonneg B k)).trans ?_
  rw [columnError, playbackError, ← exp_add, ← exp_add, exp_le_exp]
  have mult : 0 ≤ 2 * (N : ℝ) + 5 := by positivity
  linarith only [gain, mul_le_mul_of_nonneg_left linear mult]

end SectionConjecture.LogBound.TorusExpansion
