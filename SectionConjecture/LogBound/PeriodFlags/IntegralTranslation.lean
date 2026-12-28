import SectionConjecture.LogBound.ShortTranslations.Monomials
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.PolynomialSubstitutionDegree
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Integral translations of the geometric polynomial columns

An integral change of the logarithm at a lift changes the polynomial
coordinates by P(X) ↦ P(X + z). The same matrix acts over every ring,
and both this matrix and its inverse can only lower the degree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open MvPolynomial Matrix ShortTranslations
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.PolynomialSubstitutionDegree.Construction

variable {h : ℕ} {R : Type} [CommRing R]

private theorem request_sum {d : ℕ} (i : Request h d) :
    (Finsupp.equivFunOnFinite.symm i.exp).sum (fun _ e => e) = i.degree := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

private theorem ordinary_eq {d : ℕ} (x : Request h d → R)
    (p : MvPolynomial (Fin h) R) (hp : p.totalDegree ≤ d)
    (hx : ∀ i : Request h d, x i = p.coeff (Finsupp.equivFunOnFinite.symm i.exp)) :
    (ordinary R h d x : MvPolynomial (Fin h) R) = p := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.sum (fun _ i => i) ≤ d
  · let i : Request h d := ⟨m, by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hm⟩
    have he : Finsupp.equivFunOnFinite.symm i.exp = m :=
      Finsupp.equivFunOnFinite_symm_coe m
    rw [← he, coeff_ordinary, hx]
  · have ht := Nat.lt_of_not_ge hm
    have hd := (mem_restrictTotalDegree _ _ _).mp (ordinary R h d x).property
    rw [coeff_eq_zero_of_totalDegree_lt (hd.trans_lt ht),
      coeff_eq_zero_of_totalDegree_lt (hp.trans_lt ht)]

private theorem degree_letter (z : Fin h → R) (i : Fin h) :
    (X i + C (z i)).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (variable_degree i) (by simp))

private def translateMatrix (d : ℕ) (z : Fin h → R) : Matrix (Request h d) (Request h d) R :=
  Matrix.of fun i j =>
    (aeval (fun k => X k + C (z k)) (monomial (Finsupp.equivFunOnFinite.symm j.exp) (1 : R))).coeff
      (Finsupp.equivFunOnFinite.symm i.exp)

private theorem ordinary_translateMatrix (d : ℕ) (z : Fin h → R) (x : Request h d → R) :
    (ordinary R h d (translateMatrix d z *ᵥ x) : MvPolynomial (Fin h) R) =
      aeval (fun j => X j + C (z j)) (ordinary R h d x : MvPolynomial (Fin h) R) := by
  apply ordinary_eq
  · have hd := (mem_restrictTotalDegree _ _ _).mp (ordinary R h d x).property
    simpa only [mul_one] using
      (totalDegree_aeval_le _ 1 (degree_letter z) (ordinary R h d x)).trans
        (Nat.mul_le_mul_right 1 hd)
  · intro i
    rw [ordinary_apply, map_sum, coeff_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [translateMatrix, Matrix.of_apply, map_smul, coeff_smul, smul_eq_mul,
      mul_comm (x j)]

private theorem translateMatrix_mul (d : ℕ) (z w : Fin h → R) :
    translateMatrix d z * translateMatrix d w = translateMatrix d (z + w) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← Matrix.mulVec_mulVec]
  apply ordinary_injective
  apply Subtype.ext
  rw [ordinary_translateMatrix, ordinary_translateMatrix, ordinary_translateMatrix,
    comp_aeval_apply]
  simp only [map_add, aeval_X, aeval_C, algebraMap_eq, Pi.add_apply, add_assoc]

private theorem translateMatrix_zero (d : ℕ) : translateMatrix d (0 : Fin h → R) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [Matrix.one_mulVec]
  apply ordinary_injective
  apply Subtype.ext
  rw [ordinary_translateMatrix]
  simp only [Pi.zero_apply, map_zero, add_zero, aeval_X_left_apply]

private theorem translateMatrix_cast (d : ℕ) (z : Fin h → ℤ) :
    (translateMatrix d z).map (Int.cast : ℤ → R) = translateMatrix d (fun j => (z j : R)) := by
  ext i j
  let σ := Int.castRingHom R
  change σ ((aeval (fun k => X k + C (z k))
    (monomial (Finsupp.equivFunOnFinite.symm j.exp) (1 : ℤ))).coeff
      (Finsupp.equivFunOnFinite.symm i.exp)) = _
  rw [← MvPolynomial.coeff_map σ]
  simp only [translateMatrix, Matrix.of_apply, aeval_monomial, Finsupp.prod, map_one,
    one_mul, map_prod, map_pow, map_add, MvPolynomial.map_X, MvPolynomial.map_C] <;> rfl

/-- Integral change of the ordinary polynomial variables by an integer cycle. -/
def translateGL (d : ℕ) (z : Fin h → ℤ) : GL (Request h d) ℤ where
  val := translateMatrix d z
  inv := translateMatrix d (-z)
  val_inv := by rw [translateMatrix_mul, add_neg_cancel, translateMatrix_zero]
  inv_val := by rw [translateMatrix_mul, neg_add_cancel, translateMatrix_zero]

theorem translateGL_inv (d : ℕ) (z : Fin h → ℤ) :
    (translateGL d z)⁻¹ = translateGL d (-z) := Units.ext rfl

theorem translateGL_add (d : ℕ) (z w : Fin h → ℤ) :
    translateGL d (z + w) = translateGL d z * translateGL d w :=
  Units.ext (translateMatrix_mul d z w).symm

theorem translateGL_zero (d : ℕ) : translateGL d (0 : Fin h → ℤ) = 1 :=
  Units.ext (translateMatrix_zero d)

theorem translateGL_degree (d : ℕ) (z : Fin h → ℤ) (i j : Request h d)
    (nz : (translateGL d z).val i j ≠ 0) : i.degree ≤ j.degree := by
  have hd := totalDegree_aeval_monomial_le _ 1 (degree_letter z)
    (Finsupp.equivFunOnFinite.symm j.exp) (1 : ℤ)
  rw [mul_one, request_sum] at hd
  by_contra bad
  have lt := Nat.lt_of_not_ge bad
  rw [← request_sum i] at lt
  exact nz (coeff_eq_zero_of_totalDegree_lt (hd.trans_lt lt))

/-- Interpret the same integer matrix over the complex numbers or a digit ring. -/
theorem ordinary_translateGL (d : ℕ) (z : Fin h → ℤ) {R : Type} [CommRing R]
    (x : Request h d → R) :
    (ordinary R h d ((translateGL d z).val.map (Int.cast : ℤ → R) *ᵥ x) :
        MvPolynomial (Fin h) R) =
      aeval (fun j => X j + C (z j : R)) (ordinary R h d x : MvPolynomial (Fin h) R) := by
  change (ordinary R h d ((translateMatrix d z).map (Int.cast : ℤ → R) *ᵥ x) :
    MvPolynomial (Fin h) R) = _
  rw [translateMatrix_cast, ordinary_translateMatrix]

end SectionConjecture.LogBound.PeriodFlags
