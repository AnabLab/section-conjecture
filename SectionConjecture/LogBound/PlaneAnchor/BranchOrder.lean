import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial

/-- Changing from a finite abscissa to its reciprocal rescales the ordinate.
The resultant here is taken before any squarefree reduction. -/
theorem scaled_branch {d : ℕ} (hd : 0 < d) (p q : ℂ[X]) (hp : p.natDegree = d)
    (t : ℂ) (ht : t ≠ 0) (rel : ∀ y, q.eval (t * y) = t ^ d * p.eval y) :
    q.resultant q.derivative d (d - 1) =
      t ^ (d * (d - 1)) * p.resultant p.derivative d (d - 1) := by
  -- The positivity of `d` is not needed: `natDegree_derivative` holds in every degree.
  have _ := hd
  have hq : q = p.scaleRoots t := Polynomial.funext fun z => by
    rw [← mul_inv_cancel_left₀ ht z, rel, scaleRoots_eval_mul, hp]
  have hq' : q.derivative = p.derivative.scaleRoots t := by
    ext i
    rw [hq, coeff_derivative, coeff_scaleRoots, coeff_scaleRoots, coeff_derivative,
      natDegree_derivative, hp, show d - 1 - i = d - (i + 1) by omega]
    ring
  have h := resultant_scaleRoots p p.derivative t
  rw [natDegree_scaleRoots, natDegree_scaleRoots, natDegree_derivative, hp] at h
  rw [hq', hq, h]

/-- If the reciprocal branch polynomial is nonzero at infinity,
the predicted degree is exact. -/
theorem reciprocal_order {m : ℕ} (D E : ℂ[X]) (h : E.eval 0 ≠ 0)
    (rel : ∀ t : ℂ, t ≠ 0 → E.eval t = t ^ m * D.eval t⁻¹) :
    D.natDegree = m := by
  have hD : D ≠ 0 := by
    rintro rfl
    have hE : E * X = 0 := Polynomial.funext fun z => by
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · simp [rel z hz]
    rcases mul_eq_zero.mp hE with hE | hX
    · exact h (by simp [hE])
    · exact X_ne_zero hX
  have key : X ^ D.natDegree * E = X ^ m * D.reverse := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
    refine Polynomial.funext fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
      have h2 := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ D
      rw [eval₂_id, eval₂_id, invOf_eq_inv, inv_inv] at h2
      have hzn : z ^ D.natDegree * z⁻¹ ^ D.natDegree = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
      simp only [eval_mul, eval_pow, eval_X, rel z hz, ← h2]
      linear_combination (z * z ^ m * D.reverse.eval z) * hzn
  have hmn : m ≤ D.natDegree := by
    by_contra hc
    apply h
    have := Polynomial.ext_iff.mp key D.natDegree
    simpa [coeff_X_pow_mul', hc, coeff_zero_eq_eval_zero] using this
  have hnm : D.natDegree ≤ m := by
    by_contra hc
    apply leadingCoeff_ne_zero.mpr hD
    have := Polynomial.ext_iff.mp key m
    simpa [coeff_X_pow_mul', hc] using this.symm
  omega

end SectionConjecture.LogBound.PlaneAnchor.Comb
