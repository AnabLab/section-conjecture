import SectionConjecture.LogBound.PlaneAnchor.FormMinor

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

theorem diagonal_nonsingular {K : Type} [Field K] [CharZero K] {d : ℕ} (hd : 3 ≤ d)
    (a : Fin 3 → K) (ha : ∀ i, a i ≠ 0) :
    (matrix d (∑ i : Fin 3, C (a i) * X i ^ d)).det ≠ 0 := by
  have hpd (p : Fin 3) : pderiv p (∑ i : Fin 3, C (a i) * X i ^ d) =
      monomial (Finsupp.single p (d - 1)) ((d : K) * a p) := by
    rw [map_sum, Finset.sum_eq_single p]
    · rw [pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one,
        nsmul_eq_mul, X_pow_eq_monomial, ← map_natCast C, C_mul_monomial, C_mul_monomial,
        mul_one, mul_comm]
    · intro i _ hi
      rw [pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_of_ne hi, smul_zero, smul_zero,
        mul_zero]
    · simp
  have hcol (j : Terms (bound d)) : column d (∑ i : Fin 3, C (a i) * X i ^ d) j =
      monomial j.val ((d : K) * a (pivot d j.val)) := by
    rw [column, hpd, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (pivot_le d j)]
  have hmat : matrix d (∑ i : Fin 3, C (a i) * X i ^ d) =
      Matrix.diagonal fun j => (d : K) * a (pivot d j.val) := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [matrix, hcol]
    · simp [matrix, hcol, coeff_monomial, h, Subtype.ext_iff.not.1 h.symm]
  rw [hmat, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ =>
    mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (ha _)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
