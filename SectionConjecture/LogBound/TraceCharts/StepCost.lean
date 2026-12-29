import SectionConjecture.LogBound.TraceCharts.WindowBounds

/-!
# Exponential cost of a normalized step

Trmark 437–483. Charge both frame weights once per step. The
dependence on the regular functions is linear in their logarithmic
bound and in the total order, including when an order vanishes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open Real (exp log)

/-- Both directions of a normalized step admit the same exponential
allowance when the two frame weights are bounded by `W`. -/
theorem stepBound_le_exp (d m : ℕ) {W M E : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hE : 1 ≤ E) :
    max 1 (stepBound d m W M E) ≤
      exp (2 * log (1 + W * M) + (d + m : ℝ) * (6 + 2 * log E)) := by
  have hWM : 1 ≤ 1 + W * M := le_add_of_nonneg_right (mul_nonneg hW hM)
  apply max_le
  · have := Real.log_nonneg hWM
    have := Real.log_nonneg hE
    exact Real.one_le_exp (by positivity)
  have hn : (d + m : ℝ) ≤ exp (d + m) := by
    linarith [Real.add_one_le_exp (d + m : ℝ)]
  have hd : (d : ℝ) ≤ exp (d + m) := (le_add_of_nonneg_right (Nat.cast_nonneg m)).trans hn
  have hm : (m : ℝ) ≤ exp (d + m) := (le_add_of_nonneg_left (Nat.cast_nonneg d)).trans hn
  have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have hw : W * M ≤ exp (log (1 + W * M)) := by
    rw [Real.exp_log (zero_lt_one.trans_le hWM)]
    exact le_add_of_nonneg_left zero_le_one
  have he : E ≤ exp (log E) := (Real.exp_log (zero_lt_one.trans_le hE)).symm.le
  rw [stepBound_eq]
  calc
    _ ≤ exp (d + m) ^ 2 * exp 1 ^ (d + m) * (exp (d + m) * exp (d + m)) *
        exp (log (1 + W * M)) ^ 2 * (exp 1 * exp (log E) ^ 2) ^ (d + m) := by
      gcongr
    _ = _ := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_add, Nat.cast_ofNat]
      congr 1
      ring

end SectionConjecture.LogBound.TraceCharts
