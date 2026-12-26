import SectionConjecture.LogBound.PriceBounds.Cutoffs
import SectionConjecture.LogBound.Scales.Rounding

/-!
# The Taylor contribution at the request embedding

Proof-InternalSpecialization §8, trmark 296–298. On the finite list of
paired orders the moving order can absorb the cost of a transport
linear in the Taylor order, even with a factor of the scale. The
factorial in the rounding already gives the needed amplitude bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison

/-- The root in the rounding formula is an integer. As soon as the
scale exceeds one, it is therefore at least two. -/
theorem Scales.Rounded.dyadic_le {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop}
    (u : Scales.Rounded K α P) {i m : ℕ} (hk : 2 ≤ (u.k i : ℝ)) (hm : m ≤ u.depth i) :
    (2 : ℝ) ^ m ≤ u.k i := by
  have h : 2 ≤ u.k i := by exact_mod_cast hk
  suffices 2 ^ m ≤ u.k i by exact_mod_cast this
  rw [u.formula] at h ⊢
  let r := ⌊(K (u.index i) : ℝ) ^ (α / (u.depth i).factorial)⌋₊
  have hr : 2 ≤ r := by
    by_contra! ht
    have : r ^ (u.depth i).factorial ≤ 1 :=
      pow_le_one₀ (Nat.zero_le _) (Nat.le_of_lt_succ ht)
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (h.trans this)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (hm.trans (Nat.self_le_factorial _))).trans (Nat.pow_le_pow_left hr _)

namespace PriceBounds.Cutoffs

variable {k : ℝ} {m b j : ℕ} (c : Cutoffs k (Flags.Amplitude.dyadic m) b j)

/-- Compare the two orders before multiplying by the common
temperature. The three extra replica bits cancel. -/
theorem taylor_scale (hk : 2 ≤ k) (hm : (2 : ℝ) ^ m ≤ k) :
    (2 : ℝ) ^ c.taylor * k ^ 7 ≤ 2 ^ c.moving := by
  have hp : 0 < k := by linarith
  have ht : 0 < temperature b (j + 3) := div_pos (tick_pos b) (by positivity)
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc]
  calc
    _ ≤ k * √(Real.log k) / k ^ 9 * k ^ 7 :=
      mul_le_mul_of_nonneg_right c.taylor_upper (by positivity)
    _ = k⁻¹ * √(Real.log k) := by field_simp
    _ ≤ Flags.Amplitude.dyadic m * √(Real.log k) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hm) (by positivity)
    _ ≤ _ := c.lower

/-- In particular a fixed nonunit in a pure transport may cost a
constant times one plus the Taylor order, even at the full scale. -/
theorem taylor_le_moving (hk : 2 ≤ k) (hm : (2 : ℝ) ^ m ≤ k) :
    (1 + (2 : ℝ) ^ c.taylor) * k ≤ (2 : ℝ) ^ c.moving := by
  have h : 1 ≤ k := by linarith
  have ht : 1 ≤ (2 : ℝ) ^ c.taylor := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ((2 : ℝ) ^ c.taylor * k) * k := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact (show 1 + (2 : ℝ) ^ c.taylor ≤ 2 ^ c.taylor * 2 by linarith).trans
        (mul_le_mul_of_nonneg_left hk (by positivity))
    _ = (2 : ℝ) ^ c.taylor * k ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ c.taylor * k ^ 7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide)) (by positivity)
    _ ≤ _ := c.taylor_scale hk hm

end PriceBounds.Cutoffs
end SectionConjecture.LogBound
