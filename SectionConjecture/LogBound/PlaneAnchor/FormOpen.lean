import SectionConjecture.LogBound.PlaneAnchor.MinorDiagonal
import SectionConjecture.LogBound.PlaneAnchor.MinorEvaluation

/-!
# The principal open of forms for the rotation loops
All the diagonal forms with nonzero entries, including the Fermat point,
belong to the same principal open of the universal family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink

variable {d : ℕ} {E : IntermediateField ℚ ℂ}

/-- Evaluate the open condition on the coefficient vector of an actual equation. -/
theorem test_coeff (E : IntermediateField ℚ ℂ) {F : MvPolynomial (Fin 3) ℂ}
    (h : F.IsHomogeneous d) :
    aeval (fun m : Terms d => F.coeff m.val) (test d E) = (matrix d F).det := by
  rw [aeval_def, eval₂_test, form_coeff h]

private theorem homogeneous_diag (d : ℕ) (a : Fin 3 → ℂ) :
    (∑ i, C (a i) * X i ^ d).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X_pow (a i) i d)

/-- This open simultaneously contains the two rotation orbits. -/
theorem good_diagonal (A : Plain E (Terms d)) (ht : A.poly = test d E) (hd : 3 ≤ d)
    (a : Fin 3 → ℂ) (ha : ∀ i, a i ≠ 0) :
    (fun m : Terms d => (∑ i, C (a i) * X i ^ d).coeff m.val) ∈ A.good := by
  change aeval _ A.poly ≠ (0 : ℂ)
  rw [ht, test_coeff E (homogeneous_diag d a)]
  exact diagonal_nonsingular hd a ha

/-- Choose the smooth-forms open with the Fermat point before selecting the pencil. -/
theorem exists_fermat (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (hd : 3 ≤ d) :
    ∃ (A : Plain E (Terms d)) (p : A.H.Pt),
      A.poly = test d E ∧ form (A.coord p) =
        (X 2 : MvPolynomial (Fin 3) ℂ) ^ d + X 0 ^ d - X 1 ^ d := by
  let a : Fin 3 → ℂ := ![1, -1, 1]
  have ha : ∀ i, a i ≠ 0 := by intro i; fin_cases i <;> simp [a]
  have ne : test d E ≠ 0 := by
    have h := diagonal_nonsingular hd a ha
    rw [← test_coeff E (homogeneous_diag d a)] at h
    exact fun he => h (by rw [he, map_zero])
  let A : Plain E (Terms d) := ⟨test d E, ne⟩
  refine ⟨A, A.point _ (good_diagonal A rfl hd a ha), rfl, ?_⟩
  rw [A.coord_point, form_coeff (homogeneous_diag d a)]
  simp [Fin.sum_univ_succ, a]
  ring

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
