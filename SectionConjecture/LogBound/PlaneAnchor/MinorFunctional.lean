import SectionConjecture.LogBound.PlaneAnchor.FormMinor
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

/-- A singular minor gives a functional that is nonzero on at least
one degree-N monomial but annihilates each selected column. -/
theorem minor_functional {d : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (h : (matrix d F).det = 0) :
    ∃ L : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ℂ,
      (∀ m : Terms (bound d), L (column d F m) = 0) ∧
      ∃ i j : ℕ, i + j ≤ bound d ∧
        L (X 2 ^ i * X 0 ^ j * X 1 ^ (bound d - (i + j))) ≠ 0 := by
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
  let L : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ℂ := ∑ n, v n • lcoeff ℂ n.val
  have hL (p : MvPolynomial (Fin 3) ℂ) : L p = ∑ n, v n * p.coeff n.val := by
    simp [L]
  have hdeg : k.val 0 + k.val 1 + k.val 2 = bound d := by
    have hk' := k.property
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hk'
  have hsum : Finsupp.single 2 (k.val 2) + Finsupp.single 0 (k.val 0) +
      Finsupp.single 1 (k.val 1) = k.val := by
    ext t
    fin_cases t <;> simp
  have hmon : X 2 ^ k.val 2 * X 0 ^ k.val 0 * X 1 ^ k.val 1 =
      (monomial k.val 1 : MvPolynomial (Fin 3) ℂ) := by
    simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul, hsum]
  refine ⟨L, fun m => ?_, k.val 2, k.val 0, by omega, ?_⟩
  · rw [hL]
    simpa [Matrix.vecMul, dotProduct, matrix] using congr_fun hvM m
  · rw [show bound d - (k.val 2 + k.val 0) = k.val 1 by omega, hmon, hL,
      Finset.sum_eq_single k]
    · simpa using hk
    · intro n _ hn
      rw [coeff_monomial, ite_eq_right (fun e => hn (Subtype.ext e.symm)), mul_zero]
    · simp

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
