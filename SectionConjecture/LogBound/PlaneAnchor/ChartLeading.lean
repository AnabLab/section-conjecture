import SectionConjecture.LogBound.PlaneAnchor.TwoOrdinates
import SectionConjecture.LogBound.PlaneAnchor.LeadingJacobian
import Mathlib.Algebra.Polynomial.Bivariate

/-! # The equation on the fibre at infinity

In C2.1–2 of the plane construction on issue #2721, the degree-`m` part
of the first chart equation evaluated at (1,z) is the equation cut out
by the opposite chart over u = 0.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial

variable {K : Type} [Field K]

private lemma infinity_monomial (m i j : ℕ) (a : K) :
    Adjoint.atInfinity (MvPolynomial.homogeneousComponent m
      (Bivariate.equivMvPolynomial K (monomial i (monomial j a)))) =
      if m = j + i then monomial i a else 0 := by
  have h := (MvPolynomial.isHomogeneous_C_mul_X_pow a (0 : Fin 2) j).mul
    (MvPolynomial.isHomogeneous_X_pow 1 i)
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow,
    Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X,
    Bivariate.equivMvPolynomial_X]
  rw [MvPolynomial.homogeneousComponent_of_mem h]
  split <;> simp [Adjoint.atInfinity]

private lemma coeff_infinity (m i : ℕ) (H : K[X][X]) :
    (Adjoint.atInfinity (MvPolynomial.homogeneousComponent m
      (Bivariate.equivMvPolynomial K H))).coeff i =
      if i ≤ m then (H.coeff i).coeff (m - i) else 0 := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold Adjoint.atInfinity at *
    simp only [map_add, coeff_add, hp, hq]
    split <;> simp
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      unfold Adjoint.atInfinity at *
      simp only [map_add, coeff_add, hp, hq]
      split <;> simp
    | monomial j a =>
      rw [infinity_monomial]
      by_cases hn : n = i
      · subst n
        simp only [coeff_monomial_same, coeff_monomial, apply_ite (fun p : K[X] => p.coeff i),
          coeff_zero]
        split_ifs <;> first | rfl | omega
      · split <;> simp [coeff_monomial, hn]

/-- Restricting the leading homogeneous part to (1,z) recovers the opposite
chart equation on the fibre u = 0. -/
theorem ChartDegrees.infinity {m : ℕ} {H G : K[X][X]} (h : ChartDegrees m H G) :
    Adjoint.atInfinity (MvPolynomial.homogeneousComponent m
      (Bivariate.equivMvPolynomial K H)) = G.map (Polynomial.evalRingHom 0) := by
  ext i
  rw [coeff_infinity, coeff_map]
  by_cases hi : i ≤ m
  · rw [ite_eq_left hi, (h.2.2.2.2 i hi).2, coeff_zero_eq_eval_zero]
    rfl
  · have hG : G.natDegree < i := h.2.2.2.1.trans_lt (lt_of_not_ge hi)
    rw [ite_eq_right hi, coeff_eq_zero_of_natDegree_lt hG, map_zero]

end SectionConjecture.LogBound.PlaneAnchor
