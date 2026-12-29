import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

/-- Read a degree-d plane curve off the projection centre on every vertical
line, even when the fibre has multiple points or the curve is singular. -/
theorem vertical_degree {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 3) ℂ)
    (hom : F.IsHomogeneous d) (h : eval ![1, 0, 0] F ≠ 0) (x : ℂ) :
    let l := eval ![1, 0, 0] F
    let p := Polynomial.C l⁻¹ * eval₂ Polynomial.C ![Polynomial.X, 1, Polynomial.C x] F
    p.Monic ∧ p.natDegree = d ∧
      (∀ y, p.eval y = l⁻¹ * eval ![y, 1, x] F) ∧
      ∃ y : ℂ, eval ![y, 1, x] F = 0 := by
  intro l p
  -- On the support of `F` the three exponents add up to `d`.
  have hsum (m : Fin 3 →₀ ℕ) (hm : m ∈ F.support) : m 0 + m 1 + m 2 = d := by
    have hw := hom.degree_eq_sum_deg_support hm
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_three] at hw
    exact hw.symm
  -- The substituted polynomial, one monomial of `F` at a time.
  have hq : eval₂ Polynomial.C ![Polynomial.X, 1, Polynomial.C x] F =
      ∑ m ∈ F.support, Polynomial.monomial (m 0) (F.coeff m * x ^ m 2) := by
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hdeg : (eval₂ Polynomial.C ![Polynomial.X, 1, Polynomial.C x] F).natDegree ≤ d := by
    rw [hq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by have := hsum m hm; omega)
  -- Only the monomial `y ^ d` reaches degree `d`, and it is also the one seen at `[1, 0, 0]`.
  have hcoeff : (eval₂ Polynomial.C ![Polynomial.X, 1, Polynomial.C x] F).coeff d = l := by
    rw [hq, Polynomial.finsetSum_coeff]
    simp only [l, eval_eq', Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm3 := hsum m hm
    rw [Polynomial.coeff_monomial]
    by_cases h0 : m 0 = d
    · have h1 : m 1 = 0 := by omega
      have h2 : m 2 = 0 := by omega
      simp [h0, h1, h2]
    · rcases (by omega : m 1 ≠ 0 ∨ m 2 ≠ 0) with h1 | h2
      · simp [h0, zero_pow h1]
      · simp [h0, zero_pow h2]
  have hpd : p.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans hdeg
  have hpc : p.coeff d = 1 := by
    rw [Polynomial.coeff_C_mul, hcoeff, inv_mul_cancel₀ h]
  have hnat : p.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hpd (hpc ▸ one_ne_zero)
  have heval (y : ℂ) : p.eval y = l⁻¹ * eval ![y, 1, x] F := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, hq, Polynomial.eval_finsetSum, eval_eq']
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.eval_monomial, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow,
      mul_one]
    ring
  refine ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one d hpd hpc, hnat, heval, ?_⟩
  obtain ⟨y, hy⟩ :=
    Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp (hnat ▸ hd))
  refine ⟨y, ?_⟩
  have hy' := heval y
  rw [hy.eq_zero] at hy'
  exact (mul_eq_zero.mp hy'.symm).resolve_left (inv_ne_zero h)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
