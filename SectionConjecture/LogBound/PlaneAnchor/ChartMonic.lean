import SectionConjecture.LogBound.PlaneAnchor.TwoOrdinates
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Degrees of the plane equation in the two chart coordinates -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial

variable {K : Type} [Field K]

private theorem degrees_of_abscissa (p : K[X]) :
    (Bivariate.equivMvPolynomial K (C p)).degreeOf 1 = 0 ∧
    (Bivariate.equivMvPolynomial K (C p)).totalDegree ≤ p.natDegree := by
  have he := congrArg (fun q : K[X] => Bivariate.equivMvPolynomial K (C q))
    p.as_sum_range_C_mul_X_pow
  simp only [map_sum, map_mul, map_pow, Bivariate.equivMvPolynomial_C_C,
    Bivariate.equivMvPolynomial_C_X] at he
  rw [he]
  constructor
  · refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans ?_)
    refine Finset.sup_le fun i _ => (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_pow_of_ne i (by decide), zero_add]
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun i hi => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

/-- Removing the leading ordinate power leaves a polynomial of smaller
ordinate degree, with total degree still bounded by the chart degree. -/
theorem ChartDegrees.monic_tail {m : ℕ} {H G : K[X][X]} (h : ChartDegrees m H G)
    (hm : 0 < m) : ∃ B : MvPolynomial (Fin 2) K, B.degreeOf 1 < m ∧ B.totalDegree ≤ m ∧
      Bivariate.equivMvPolynomial K H = MvPolynomial.X 1 ^ m + B := by
  have he := congrArg (Bivariate.equivMvPolynomial K) h.1.as_sum
  simp only [h.2.2.1, map_add, map_sum, map_mul, map_pow, Bivariate.equivMvPolynomial_X] at he
  refine ⟨_, ?_, ?_, he⟩
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans_lt ((Finset.sup_lt_iff hm).mpr ?_)
    intro i hi
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans_lt ?_
    rw [(degrees_of_abscissa _).1, MvPolynomial.degreeOf_X_self_pow, zero_add]
    exact Finset.mem_range.mp hi
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun i hi => (MvPolynomial.totalDegree_mul _ _).trans ?_
    have him := (Finset.mem_range.mp hi).le
    rw [MvPolynomial.totalDegree_X_pow]
    exact (Nat.add_le_add_right ((degrees_of_abscissa _).2.trans
      (h.2.2.2.2 i him).1) i).trans_eq (Nat.sub_add_cancel him)

/-- The leading ordinate power realizes the total degree of the chart equation. -/
theorem ChartDegrees.total {m : ℕ} {H G : K[X][X]} (h : ChartDegrees m H G)
    (hm : 0 < m) : (Bivariate.equivMvPolynomial K H).totalDegree = m := by
  obtain ⟨B, hy, hb, he⟩ := h.monic_tail hm
  rw [he]
  apply le_antisymm
  · exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X_pow _ _).le hb)
  · have hle := MvPolynomial.degreeOf_le_totalDegree
      (MvPolynomial.X (1 : Fin 2) ^ m + B) 1
    rwa [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (by simpa using hy),
      MvPolynomial.degreeOf_X_self_pow] at hle

end SectionConjecture.LogBound.PlaneAnchor
