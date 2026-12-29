import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The trace and norm on the quadratic projection

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026).
The discriminant of `t² - (1+z^ℓ)t + αz^ℓ` has only simple roots. Hence
coprimality of `P` and `B` implies coprimality of the trace and the norm of
`P(z) + t B(z)` when that norm is a proper power.
-/

namespace SectionConjecture.Phase2.NodeAnnulus

open Polynomial

variable {K : Type} [Field K] [CharZero K] {α : K} {ℓ m : ℕ}

private theorem simple_discriminant (hℓ : 0 < ℓ) (h0 : α ≠ 0) (h1 : α ≠ 1) (a : K) :
    let Δ := (1 + X ^ ℓ) ^ 2 - C (4 * α) * X ^ ℓ
    Δ.eval a = 0 → Δ.derivative.eval a ≠ 0 := by
  intro Δ ha
  simp only [Δ, eval_sub, eval_pow, eval_add, eval_one, eval_X, eval_mul, eval_C] at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [zero_pow hℓ.ne'] at ha
  have hne : 2 * (1 + a ^ ℓ) - 4 * α ≠ 0 := by
    intro he
    have h : 4 * α * (1 - α) = 0 := by
      linear_combination ha - ((1 + a ^ ℓ) / 2 - α) * he
    exact (mul_ne_zero (mul_ne_zero (by norm_num) h0) (sub_ne_zero.mpr h1.symm)) h
  have he : Δ.derivative.eval a =
      (2 * (1 + a ^ ℓ) - 4 * α) * (ℓ : K) * a ^ (ℓ - 1) := by
    simp only [Δ, map_sub, derivative_sq, map_add, derivative_one, derivative_X_pow,
      derivative_C_mul, eval_sub, eval_mul, eval_add, eval_one, eval_C, eval_X, eval_pow, eval_zero]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero hne (Nat.cast_ne_zero.mpr hℓ.ne')) (pow_ne_zero _ ha0)

/-- In the norm construction for §5, `prop:arbitrary-roots`, the trace cannot
vanish at a zero of the norm. A common root would have to be a multiple
zero of the discriminant. -/
theorem trace_coprime_of_norm [IsAlgClosed K] (hℓ : 0 < ℓ) (h0 : α ≠ 0)
    (h1 : α ≠ 1) (hm : 1 < m) {P B H : K[X]} (hc : IsCoprime P B)
    (hnorm : P * (P + (1 + X ^ ℓ) * B) + C α * X ^ ℓ * B ^ 2 = H ^ m) :
    IsCoprime (P + (P + (1 + X ^ ℓ) * B)) H := by
  let Δ := (1 + X ^ ℓ) ^ 2 - C (4 * α) * X ^ ℓ
  let S := P + (P + (1 + X ^ ℓ) * B)
  have he : Δ * B ^ 2 = S ^ 2 - C 4 * H ^ m := by
    rw [← hnorm]
    simp only [Δ, S, map_mul, map_ofNat]
    ring
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K S H).2
  intro a
  simp only [coe_aeval_eq_eval]
  by_contra! h
  obtain ⟨hS, hH⟩ := h
  have hB : B.eval a ≠ 0 := by
    intro hB
    have hP : P.eval a ≠ 0 := by
      have := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K P B).mp hc a
      simpa [coe_aeval_eq_eval, hB] using this
    simp only [S, eval_add, eval_mul, hB, mul_zero, add_zero, ← two_mul] at hS
    exact (mul_ne_zero two_ne_zero hP) hS
  have hΔ : Δ.eval a = 0 := by
    have h := congrArg (eval a) he
    simp only [eval_mul, eval_pow, eval_sub, hS, hH, zero_pow (by omega : m ≠ 0),
      zero_pow two_ne_zero, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hB)
  have hd := congrArg (fun Q : K[X] ↦ Q.derivative.eval a) he
  change (Δ * B ^ 2).derivative.eval a = (S ^ 2 - C 4 * H ^ m).derivative.eval a at hd
  rw [derivative_mul, map_sub derivative (S ^ 2) (C 4 * H ^ m), derivative_sq S,
    derivative_C_mul, derivative_pow H] at hd
  simp only [eval_add, eval_sub, eval_mul, eval_pow, hΔ, hS, hH, zero_pow (by omega : m - 1 ≠ 0),
    zero_mul, mul_zero, add_zero, sub_zero] at hd
  exact simple_discriminant hℓ h0 h1 a hΔ ((mul_eq_zero.mp hd).resolve_right (pow_ne_zero _ hB))

end SectionConjecture.Phase2.NodeAnnulus
