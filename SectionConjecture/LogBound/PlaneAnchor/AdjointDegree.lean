import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

private theorem chart_top {d : ℕ} (a b c : ℕ) (h : a + b + c = d) (r : ℂ) :
    (C r * (X (1 : Fin 2) ^ a * X 0 ^ c)).coeff (Finsupp.single 1 d) =
        r * ((0 : ℂ) ^ b * 0 ^ c) ∧
      (Polynomial.C r * (Polynomial.X ^ a * 0 ^ b)).coeff d = r * (0 ^ b * 0 ^ c) := by
  by_cases ha : a = d
  · have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    simp [ha, hb, hc, X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
  have ne : Finsupp.single (1 : Fin 2) a + Finsupp.single 0 c ≠ Finsupp.single 1 d := by
    intro he
    apply ha
    simpa using DFunLike.congr_fun he 1
  constructor
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
      coeff_monomial, ite_eq_right ne]
    rcases (show b ≠ 0 ∨ c ≠ 0 by omega) with hb | hc
    · simp [zero_pow hb]
    · simp [zero_pow hc]
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by omega
      simp [hb, zero_pow hc, Ne.symm ha]
    · simp [zero_pow hb]

private theorem derivative_unit {d : ℕ} (hd : 0 < d) {g : Polynomial ℂ}
    (hg : g.natDegree = d) (u : IsUnit (Polynomial.resultant g g.derivative d (d - 1))) :
    IsUnit (AdjoinRoot.mk g g.derivative) := by
  have hdg : g.derivative.natDegree ≤ d - 1 := hg ▸ Polynomial.natDegree_derivative_le g
  obtain ⟨p, q, _, _, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant g g.derivative
    hg.le hdg (.inl hd.ne')
  have hu := (u.map Polynomial.C).map (AdjoinRoot.mk g)
  rw [← h, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- Degree and derivative tests on both affine restrictions in the
coordinate order Y,Z,X. The homogeneous equation may be singular. -/
theorem adjoint_degree {d : ℕ} (hd : 0 < d)
    (F : MvPolynomial (Fin 3) ℂ) (hf : F.IsHomogeneous d)
    (hc : eval ![1, 0, 0] F ≠ 0) :
    let f : MvPolynomial (Fin 2) ℂ := eval₂Hom C ![X 1, 1, X 0] F
    let g : Polynomial ℂ := eval₂Hom Polynomial.C ![Polynomial.X, 0, 1] F
    f.totalDegree = d ∧ f.coeff (Finsupp.single 1 d) ≠ 0 ∧ g.natDegree = d ∧
      (IsUnit (Polynomial.resultant g g.derivative d (d - 1)) →
        IsUnit (AdjoinRoot.mk g g.derivative)) := by
  intro f g
  have sum (e : Fin 3 →₀ ℕ) (he : e ∈ F.support) : e 0 + e 1 + e 2 = d := by
    have h : e.degree = d := (hf.degree_eq_sum_deg_support he).symm
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
  have top : f.coeff (Finsupp.single 1 d) = eval ![1, 0, 0] F ∧
      g.coeff d = eval ![1, 0, 0] F := by
    unfold f g
    rw [F.as_sum, map_sum, map_sum, map_sum, coeff_sum, Polynomial.finsetSum_coeff]
    constructor
    · refine Finset.sum_congr rfl fun e he => ?_
      simpa [eval₂Hom_monomial, eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three]
        using (chart_top _ _ _ (sum e he) (F.coeff e)).1
    · refine Finset.sum_congr rfl fun e he => ?_
      simpa [eval₂Hom_monomial, eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three]
        using (chart_top _ _ _ (sum e he) (F.coeff e)).2
  have hf' := top.1.trans_ne hc
  have hg : g.natDegree = d := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (top.2.trans_ne hc))
    unfold g
    rw [F.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    have h := sum e he
    by_cases hz : e 1 = 0
    · simp [eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, hz]
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · simp [eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, zero_pow hz]
  refine ⟨le_antisymm ?_ ?_, hf', hg, derivative_unit hd hg⟩
  · unfold f
    rw [F.as_sum, map_sum]
    refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun e he => ?_)
    simp only [eval₂Hom_monomial]
    simp [Finsupp.prod_fintype, Fin.prod_univ_three]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_X_pow, totalDegree_X_pow]
    have := sum e he
    omega
  · have h : (Finsupp.single (1 : Fin 2) d).degree ≤ f.totalDegree :=
      le_totalDegree (mem_support_iff.mpr hf')
    rwa [Finsupp.degree_single] at h

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
