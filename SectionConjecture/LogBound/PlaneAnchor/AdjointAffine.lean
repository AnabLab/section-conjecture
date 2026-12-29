import SectionConjecture.LogBound.PlaneAnchor.LeadingJacobian
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

variable {A : Type} [CommRing A]

/-- Specialization of a homogeneous polynomial to affine-linear coordinates
with entries of degree at most one. -/
theorem affine_bound {d : ℕ} {F : MvPolynomial (Fin 3) A} (h : F.IsHomogeneous d)
    (v : Fin 3 → MvPolynomial (Fin 2) A) (hv : ∀ i, (v i).totalDegree ≤ 1) :
    (eval₂Hom C v F).totalDegree ≤ d := by
  rw [coe_eval₂Hom, eval₂_eq']
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans ?_
  have hd : ∑ i, m i = d := by
    simpa only [← Finsupp.degree_apply, Finsupp.degree_eq_sum] using
      (h.degree_eq_sum_deg_support hm).symm
  rw [← hd]
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow ..).trans ?_
  simpa only [mul_one] using Nat.mul_le_mul_left (m i) (hv i)

/-- A free coordinate derivative commutes with the chart substitution. -/
theorem affine_partial (F : MvPolynomial (Fin 3) A)
    (v : Fin 3 → MvPolynomial (Fin 2) A) (i : Fin 3) (j : Fin 2)
    (hv : ∀ k, pderiv j (v k) = if k = i then 1 else 0) :
    pderiv j (eval₂Hom C v F) = eval₂Hom C v (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, map_mul, eval₂Hom_X', hp, hv, pderiv_X]
    by_cases hk : k = i <;> simp [hk]

/-- The degree-d block on the chart Z = 1 is the restriction at infinity,
in the projective order Y,Z,X. -/
theorem affine_leading {d : ℕ} {F : MvPolynomial (Fin 3) A} (h : F.IsHomogeneous d) :
    atInfinity (homogeneousComponent d
      (eval₂Hom C ![X 1, 1, X 0] F : MvPolynomial (Fin 2) A)) =
    eval₂ Polynomial.C ![Polynomial.X, 0, 1] F := by
  unfold atInfinity
  rw [coe_eval₂Hom, eval₂_eq', map_sum, map_sum, eval₂_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m 0 + m 1 + m 2 = d := by
    simpa only [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_three] using
      (h.degree_eq_sum_deg_support hm).symm
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  change aeval ![1, Polynomial.X] (homogeneousComponent d
      (C (F.coeff m) * (X 1 ^ m 0 * 1 ^ m 1 * X 0 ^ m 2))) =
    Polynomial.C (F.coeff m) * (Polynomial.X ^ m 0 * 0 ^ m 1 * 1 ^ m 2)
  simp only [one_pow, mul_one]
  have hterm : (C (F.coeff m) * (X 1 ^ m 0 * X 0 ^ m 2) : MvPolynomial (Fin 2) A).IsHomogeneous
      (m 0 + m 2) :=
    ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).C_mul _
  rw [homogeneousComponent_of_mem hterm]
  by_cases hz : m 1 = 0
  · have he : d = m 0 + m 2 := by omega
    simp [he, hz, Polynomial.algebraMap_eq]
  · have he : d ≠ m 0 + m 2 := by omega
    simp [he, zero_pow hz]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
