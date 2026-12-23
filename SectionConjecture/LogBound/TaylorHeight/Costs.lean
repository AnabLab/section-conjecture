import SectionConjecture.LogBound.TaylorHeight.Denominator

/-!
# Uniform slopes and offsets for Taylor coefficients

Proposition C.3 (`prop:height`), equation `eq:slopes`. Keep
the contribution of the pole in the order-independent offset.
Charge the variable root denominator only for the Taylor order,
with no multiplier involving the original coefficient degree.
-/

namespace SectionConjecture.LogBound.TaylorHeight

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places
open Real (exp log)

variable {e D : ℕ} [NeZero e] {m : ℝ}

/-- A slope or offset at the places of [S]. The summability
requirement is the one for its product-formula laws. -/
structure Cost where
  val : Place → ℝ
  nonneg : ∀ v, 0 ≤ val v
  light : Light val

namespace Cost

variable (A B : Cost)

/-- The new slope increases only at archimedean places. -/
def slope : Cost where
  val v := A.val v + v.a
  nonneg v := add_nonneg (A.nonneg v) v.a_nonneg
  light := A.light.add .a

/-- The cost of one derivative in the normalized Taylor series. -/
def step (e : ℕ) [NeZero e] : Cost where
  val v := A.val v + 2 * v.a + 2 * loss e v
  nonneg v := by
    have := A.nonneg v
    have := v.a_nonneg
    have := loss_nonneg e v
    positivity
  light := (A.light.add (.const_mul 2 .a)).add (.const_mul 2 (light_loss e))

/-- A common offset for orders 0 through D. The given pole
bound m is expressed in the original coordinate. -/
def offset (e D : ℕ) [NeZero e] (hm : 0 ≤ m) : Cost where
  val v := B.val v + m * v.a + D * (A.step e).val v
  nonneg v := add_nonneg (add_nonneg (B.nonneg v) (mul_nonneg hm v.a_nonneg))
    (mul_nonneg (Nat.cast_nonneg _) ((A.step e).nonneg v))
  light := (B.light.add (.const_mul m .a)).add (.const_mul D (A.step e).light)

variable (μ : Law)

/-- No Taylor order or variable root order enters the slope mean. -/
theorem mean_slope : μ.mean A.slope.val = μ.mean A.val + 1 := by
  change μ.mean (fun v => A.val v + v.a) = _
  rw [mean_add, Law.mean_a]

/-- Exact cost per order, including the denominator e. -/
theorem mean_step :
    μ.mean (A.step e).val = μ.mean A.val + 2 + 2 * log e := by
  change μ.mean (fun v => A.val v + 2 * v.a + 2 * loss e v) = _
  rw [mean_add, mean_add, mean_const_mul, mean_const_mul, Law.mean_a, mean_loss, mul_one]

/-- The old offset and pole enter once. Only the mean slope and
the logarithmic denominator contribute to the linear cost. -/
theorem mean_offset (hm : 0 ≤ m) :
    μ.mean (A.offset B e D hm).val =
      μ.mean B.val + m + D * (μ.mean A.val + 2 + 2 * log e) := by
  change μ.mean (fun v => B.val v + m * v.a + D * (A.step e).val v) = _
  rw [mean_add, mean_add, mean_const_mul, mean_const_mul, Law.mean_a, mul_one, mean_step]

end Cost

end
end SectionConjecture.LogBound.TaylorHeight
