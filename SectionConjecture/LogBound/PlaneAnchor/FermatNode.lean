import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Critical values of a deformed Fermat summand

Fix `d ≥ 3` and a complex number `a` whose `d`-th power is a negative real number, and let `p` be
the polynomial `X ^ d - d * a ^ (d - 1) * X + (d - 1) * a ^ d`. Every critical value of `p` lies
in the open left half-plane, except the value `0` taken at the critical point `a`. Hence the only
critical point of `(x, y) ↦ p x + p y` whose value lies in the closed right half-plane is
`(a, a)`. Its value is `0`, and the second derivative of `p` does not vanish there.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat
open Polynomial

/-- One summand of the deformed Fermat polynomial. -/
def summand (d : ℕ) (a : ℂ) : Polynomial ℂ :=
  X ^ d - C ((d : ℂ) * a ^ (d - 1)) * X + C (((d : ℂ) - 1) * a ^ d)

/-- The value of a summand at a point. -/
@[simp] lemma eval_summand (d : ℕ) (a x : ℂ) :
    (summand d a).eval x = x ^ d - d * a ^ (d - 1) * x + (d - 1) * a ^ d := by
  simp [summand]

/-- The value of the derivative of a summand at a point. -/
@[simp] lemma eval_derivative_summand (d : ℕ) (a x : ℂ) :
    (derivative (summand d a)).eval x = d * x ^ (d - 1) - d * a ^ (d - 1) := by
  rw [summand, derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_C]
  simp

/-- The value of the second derivative of a summand at a point. -/
@[simp] lemma eval_derivative_derivative_summand (d : ℕ) (a x : ℂ) :
    (derivative (derivative (summand d a))).eval x = d * ((d - 1 : ℕ) : ℂ) * x ^ (d - 2) := by
  rw [summand, derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_C,
    add_zero, derivative_sub, derivative_C_mul_X_pow, derivative_C, sub_zero, Nat.sub_sub]
  simp

/-- A complex number with a power of negative real part is nonzero. -/
private lemma ne_zero_of_re_pow_neg {d : ℕ} {a : ℂ} (hn : (a ^ d).re < 0) : a ≠ 0 := by
  rintro rfl
  rcases eq_or_ne d 0 with rfl | hd
  · norm_num at hn
  · simp [zero_pow hd] at hn

/-- A complex number of norm one other than `1` has real part less than `1`. -/
private lemma re_lt_one_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) : u.re < 1 := by
  refine (hu ▸ Complex.re_le_norm u).lt_of_ne fun h ↦ h1 ?_
  rw [Complex.eq_coe_norm_of_nonneg (Complex.re_eq_norm.mp (h.trans hu.symm)), hu,
    Complex.ofReal_one]

/-- Every critical value is strictly on the left except at the chosen critical point. -/
theorem critical {d : ℕ} (hd : 3 ≤ d) {a : ℂ}
    (ha : (a ^ d).im = 0) (hn : (a ^ d).re < 0)
    {x : ℂ} (hx : (derivative (summand d a)).eval x = 0) :
    (x = a ∧ (summand d a).eval x = 0) ∨ ((summand d a).eval x).re < 0 := by
  have ha0 : a ≠ 0 := ne_zero_of_re_pow_neg hn
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, x = a * u := ⟨x / a, by field_simp⟩
  rw [eval_derivative_summand, add_tsub_cancel_right] at hx
  rw [eval_summand, add_tsub_cancel_right]
  push_cast at hx ⊢
  have hun : u ^ n = 1 := by
    have h : ((n : ℂ) + 1) * a ^ n * (u ^ n - 1) = 0 := by rw [← hx]; ring
    simpa [sub_eq_zero, ha0, Nat.cast_add_one_ne_zero] using h
  have hval : (a * u) ^ (n + 1) - (n + 1) * a ^ n * (a * u) + (n + 1 - 1) * a ^ (n + 1) =
      n * a ^ (n + 1) * (1 - u) := by
    rw [mul_pow, pow_succ u, hun]
    ring
  rw [hval]
  rcases eq_or_ne u 1 with rfl | h1
  · simp
  · right
    have hre := re_lt_one_of_norm_eq_one (Complex.norm_eq_one_of_pow_eq_one hun (by omega)) h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    simp [Complex.mul_re, Complex.mul_im, ha]
    linarith [mul_neg_of_neg_of_pos hn (mul_pos hn0 (sub_pos.mpr hre))]

/-- There is just one singular point in the affine family over the closed
right half-plane. It has nondegenerate quadratic part. -/
theorem node {d : ℕ} (hd : 3 ≤ d) {a : ℂ}
    (ha : (a ^ d).im = 0) (hn : (a ^ d).re < 0)
    {t : ℂ} (ht : 0 ≤ t.re) (x y : ℂ) :
    let p := summand d a
    (p.eval x + p.eval y = t ∧ (derivative p).eval x = 0 ∧
      (derivative p).eval y = 0) ↔
    (t = 0 ∧ x = a ∧ y = a ∧ (derivative (derivative p)).eval a ≠ 0) := by
  dsimp only
  have hpa : (summand d a).eval a = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [eval_summand, add_tsub_cancel_right]
    push_cast
    ring
  have hpa' : (derivative (summand d a)).eval a = 0 := by
    rw [eval_derivative_summand, sub_self]
  have hpa'' : (derivative (derivative (summand d a))).eval a ≠ 0 := by
    rw [eval_derivative_derivative_summand]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ (ne_zero_of_re_pow_neg hn))
    · exact_mod_cast (by omega : d ≠ 0)
    · exact_mod_cast (by omega : d - 1 ≠ 0)
  constructor
  · rintro ⟨hsum, hx, hy⟩
    have hre : ((summand d a).eval x).re + ((summand d a).eval y).re = t.re := by
      rw [← Complex.add_re, hsum]
    rcases critical hd ha hn hx with ⟨hxa, hx0⟩ | hx0
    · rcases critical hd ha hn hy with ⟨hya, hy0⟩ | hy0
      · exact ⟨by rw [← hsum, hx0, hy0, add_zero], hxa, hya, hpa''⟩
      · rw [hx0, Complex.zero_re, zero_add] at hre
        linarith
    · rcases critical hd ha hn hy with ⟨hya, hy0⟩ | hy0
      · rw [hy0, Complex.zero_re, add_zero] at hre
        linarith
      · linarith
  · rintro ⟨rfl, rfl, rfl, -⟩
    exact ⟨by rw [hpa, add_zero], hpa', hpa'⟩

end SectionConjecture.LogBound.PlaneAnchor.Fermat
