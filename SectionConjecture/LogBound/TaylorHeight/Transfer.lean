import SectionConjecture.LogBound.TaylorHeight.Costs

/-!
# Local transfer of the Taylor estimate

Proposition C.3 (`prop:height`), final assertion. Compare the
positive part of the old exponent with that of the new one before
multiplying by the slope. The negative part costs at most the
assumed pole bound.
-/

namespace SectionConjecture.LogBound.TaylorHeight

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places
open Real (exp log)

variable {D : ℕ} {m : ℝ}

/-- The old exponent when the new numerator is j. -/
def prior (e i : ℕ) (j : ℤ) : ℤ := j + (i : ℤ) * e

/-- Taking a Taylor coefficient of order i lowers the power by i,
also for negative and fractional powers. -/
theorem power_prior (e i : ℕ) [NeZero e] (j : ℤ) :
    power e (prior e i j) = power e j + i := by
  simp only [power, prior, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have h : (e : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne e
  rw [add_div, mul_div_cancel_right₀ _ h]

/-- The additional local binomial charge is absorbed uniformly
through order D. Here x is the new exponent and t the ordinary
total degree. -/
theorem charge (A B : Cost) (e : ℕ) [NeZero e] (v : Place) (hm : 0 ≤ m)
    {i : ℕ} (hi : i ≤ D) {x t : ℝ} (ht : 0 ≤ t) (hp : -m ≤ x + i) :
    v.a * (|x + i| + i) + 2 * i * loss e v +
      (B.val v + A.val v * (t + max 0 (x + i))) ≤
    (A.offset B e D hm).val v + A.slope.val v * (t + max 0 x) := by
  have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hx : 0 ≤ max 0 x := le_max_left ..
  have h₁ : max 0 (x + i) ≤ max 0 x + i :=
    max_le (add_nonneg hx hi') (add_le_add_left (le_max_right _ _) _)
  have h₂ : |x + i| + i ≤ m + (t + max 0 x) + 2 * i := by
    have h : |x + i| ≤ m + max 0 x + i := by
      rw [abs_le]
      constructor <;> linarith [le_max_right (0 : ℝ) x]
    linarith
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) ((A.step e).nonneg v)
  dsimp only [Cost.offset, Cost.slope, Cost.step] at h₃ ⊢
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ (A.nonneg v),
    mul_le_mul_of_nonneg_left h₂ v.a_nonneg]

end
end SectionConjecture.LogBound.TaylorHeight
