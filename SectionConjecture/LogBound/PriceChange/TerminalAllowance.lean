import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

set_option linter.unusedVariables false in
/-- A single unit of the format budget pays for both possible terminal
charges. The three depths can vary with the day and the marking. -/
theorem terminal_allowance {M k a b t e n : ℝ}
    (hM : 1 ≤ M) (hk : 300 * M ≤ k)
    (ha : 0 ≤ a) (ha' : a ≤ M * k)
    (hb : 0 ≤ b) (hb' : b ≤ M * k)
    (ht : 0 ≤ t) (ht' : t ≤ M * k)
    (he : 0 ≤ e) (he' : e ≤ k)
    (hn : 0 ≤ n) (hn' : n ≤ k) :
    60 * (a + b) / k ^ 9 + e * (60 * (a + t) / k ^ 9) ≤ 1 ∧
    60 * (a + a) / k ^ 9 + 60 * (a + b + n * t) / k ^ 9 ≤ 1 := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hk9 : 0 < k ^ 9 := pow_pos (by linarith) 9
  have hMk : 0 ≤ M * k := mul_nonneg (by linarith) hk0
  have hK : M * k ≤ M * k * k := le_mul_of_one_le_right hMk hk1
  have hcube : 300 * M * (k * k) ≤ k * (k * k) :=
    mul_le_mul_of_nonneg_right hk (mul_nonneg hk0 hk0)
  have h39 : k ^ 3 ≤ k ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
  have he1 : e * (a + t) ≤ k * (M * k + M * k) :=
    mul_le_mul_of_nonneg he' (add_le_add ha' ht') he (add_nonneg hMk hMk)
  have hn1 : n * t ≤ k * (M * k) := mul_le_mul_of_nonneg hn' ht' hn hMk
  constructor
  · rw [← mul_div_assoc, ← add_div, div_le_one hk9]
    linarith
  · rw [← add_div, div_le_one hk9]
    linarith

end SectionConjecture.LogBound.PriceChange
