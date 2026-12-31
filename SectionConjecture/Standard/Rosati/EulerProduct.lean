import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.Units
import StacksFrontier.RingTheory.HilbertFunction.Numerical
import SectionConjecture.Standard.Rosati.EulerPolynomial

/-!
# The square of an Euler characteristic from the inverse product

For the polarization degree formula in the Rosati argument of §2,
`lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture*. If the product
of the two twist polynomials is a nonzero monomial, each factor is a monomial.
Shifting the origin of the first polynomial identifies its value at minus
one with the Euler characteristic of the inverse bundle.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Polynomial
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati

private theorem eval_sq_of_monomial {Q R : Polynomial ℚ} {c : ℚ} {n : ℕ}
    (hc : c ≠ 0) (h : Q * R = X ^ n * C c) :
    Q.eval 1 ^ 2 = Q.eval (-1) ^ 2 := by
  have hu : IsUnit (C c : Polynomial ℚ) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hd : Q ∣ X ^ n := hu.dvd_mul_right.mp ⟨R, h.symm⟩
  obtain ⟨i, -, hQ⟩ := (dvd_prime_pow prime_X n).mp hd
  obtain ⟨u, eq⟩ := hQ.symm
  rw [← eq, eq_C_of_degree_eq_zero (degree_coe_units u)]
  have hs : ((-1 : ℚ) ^ i) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  simp only [eval_mul, eval_pow, eval_X, eval_C, one_pow, one_mul, mul_pow, hs]

variable {k : Type} [Field k] {S : Scheme.{0}} (π : S ⟶ Sp k) [IsProper π] (L : S.Line)

/-- The twist polynomial also gives the Euler characteristic at exponent `-1`.
Compare with the polynomial obtained by starting at the inverse bundle. -/
private theorem eval_neg_one_euler (Q : Polynomial ℚ)
    (hQ : ∀ n : ℕ, Q.eval (n : ℚ) = ((L ^ n).euler π : ℚ)) :
    Q.eval (-1) = ((L⁻¹).euler π : ℚ) := by
  obtain ⟨T, hT⟩ := exists_twist_euler_polynomial π L⁻¹ L
  have shift : T.comp (X + 1) = Q := by
    apply Polynomial.eq_of_eventually_eval_natCast_eq
    refine Eventually.of_forall fun n => ?_
    rw [eval_comp, eval_add, eval_X, eval_one, ← Nat.cast_succ, hT, pow_succ',
      ← mul_assoc, inv_mul_cancel, one_mul, hQ]
  rw [← shift, eval_comp, eval_add, eval_X, eval_one, neg_add_cancel]
  simpa only [Nat.cast_zero, pow_zero, mul_one] using hT 0

private theorem euler_product_polynomial {a : ℤ} {d : ℕ}
    (h : ∀ n : ℕ, 0 < n →
      (L ^ n).euler π * ((L ^ n)⁻¹).euler π = (n : ℤ) ^ d * a) :
    ∃ Q R : Polynomial ℚ, (∀ n : ℕ, Q.eval (n : ℚ) = ((L ^ n).euler π : ℚ)) ∧
      (∀ n : ℕ, R.eval (n : ℚ) = (((L⁻¹) ^ n).euler π : ℚ)) ∧
      Q * R = X ^ d * C (a : ℚ) := by
  obtain ⟨Q, hQ⟩ := exists_twist_euler_polynomial π 1 L
  obtain ⟨R, hR⟩ := exists_twist_euler_polynomial π 1 L⁻¹
  simp only [one_mul] at hQ
  simp only [one_mul] at hR
  refine ⟨Q, R, hQ, hR, ?_⟩
  apply Polynomial.eq_of_eventually_eval_natCast_eq
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [eval_mul, hQ, hR, inv_pow, eval_mul, eval_pow, eval_X, eval_C]
  exact_mod_cast h n hn

/-- It suffices to compute the product of the two Euler characteristics on
positive tensor powers. The absolute value absorbs the sign from the
cohomological degree of the Poincaré bundle. -/
theorem sq_of_euler_inverse_product {a : ℤ} {d : ℕ} (ha : a ≠ 0)
    (h : ∀ n : ℕ, 0 < n →
      (L ^ n).euler π * ((L ^ n)⁻¹).euler π = (n : ℤ) ^ d * a) :
    |a| = (L.euler π) ^ 2 := by
  obtain ⟨Q, R, hQ, -, prod⟩ := euler_product_polynomial π L h
  have hs := eval_sq_of_monomial (by exact_mod_cast ha) prod
  have h₁ := hQ 1
  rw [Nat.cast_one, pow_one] at h₁
  rw [h₁, eval_neg_one_euler π L Q hQ] at hs
  have hsq : (L.euler π) ^ 2 = ((L⁻¹).euler π) ^ 2 := by exact_mod_cast hs
  have eq := h 1 zero_lt_one
  rw [Nat.cast_one, one_pow, one_mul, pow_one] at eq
  rw [← eq, abs_mul, ← (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq, ← sq, sq_abs]

/-- The same comparison without a nonvanishing assumption. If either
polynomial vanishes, evaluation at one or minus one gives `χ(L) = 0`. -/
theorem sq_of_euler_product {a : ℤ} {d : ℕ}
    (h : ∀ n : ℕ, 0 < n →
      (L ^ n).euler π * ((L ^ n)⁻¹).euler π = (n : ℤ) ^ d * a) :
    |a| = (L.euler π) ^ 2 := by
  by_cases ha : a = 0
  · obtain ⟨Q, R, hQ, hR, prod⟩ := euler_product_polynomial π L h
    have hz : (L.euler π : ℚ) = 0 := by
      rw [ha, Int.cast_zero, map_zero, mul_zero, mul_eq_zero] at prod
      rcases prod with h | h
      · simpa only [h, eval_zero, pow_one] using (hQ 1).symm
      · simpa only [h, eval_zero, inv_inv] using (eval_neg_one_euler π L⁻¹ R hR).symm
    have hL : L.euler π = 0 := by exact_mod_cast hz
    simp [ha, hL]
  exact sq_of_euler_inverse_product π L ha h

end SectionConjecture.Standard.Rosati
