import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A right inverse from the low moments of the test forms

This proves `face_matrix`, the matrix step of the C2 curve construction.
The product `M * S` vanishes above the anti-diagonal and equals `-1` on it. Reversing its
columns gives a lower triangular matrix with `-1` on the diagonal, so `M * S` is a unit. Then
`B = S * (M * S)⁻¹` is a right inverse of `M`, and the correction `C - B * (M * C)` is a right
multiplication by a block unitriangular matrix, so it preserves the determinant.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Matrix

variable {A K : Type*} {n : ℕ}

/-- A square matrix that vanishes above the anti-diagonal and equals `-1` on it has a unit
determinant: reversing its columns gives a lower triangular matrix with `-1` on the diagonal. -/
theorem isUnit_det_of_antidiagonal [CommRing A] {P : Matrix (Fin n) (Fin n) A}
    (h : ∀ i j : Fin n, i.val + j.val < n →
      P i j = if i.val + j.val + 1 = n then -1 else 0) :
    IsUnit P.det := by
  have hQ : (P.submatrix id Fin.revPerm).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hj := j.isLt
    simp only [submatrix_apply, id, Fin.revPerm_apply]
    rw [h i j.rev (by rw [Fin.val_rev]; omega), ite_eq_right (by rw [Fin.val_rev]; omega)]
  have hdiag : ∀ i, (P.submatrix id Fin.revPerm) i i = -1 := by
    intro i
    have hi := i.isLt
    simp only [submatrix_apply, id, Fin.revPerm_apply]
    rw [h i i.rev (by rw [Fin.val_rev]; omega), ite_eq_left (by rw [Fin.val_rev]; omega)]
  have hdet := det_of_isLowerTriangular _ hQ
  rw [det_permute'] at hdet
  simp only [hdiag, Finset.prod_const] at hdet
  have hu := (isUnit_one (M := A)).neg.pow (Finset.univ : Finset (Fin n)).card
  rw [← hdet] at hu
  exact isUnit_of_mul_isUnit_right hu

/-- The low moments of the test forms give a right inverse over the
original ring. Correcting the other columns preserves the determinant
of the full matrix, even when that determinant is not a unit. -/
theorem face_matrix [CommRing A] [Fintype K] [DecidableEq K]
    (M : Matrix (Fin n) (Fin n ⊕ K) A) (S : Matrix (Fin n ⊕ K) (Fin n) A)
    (h : ∀ i j : Fin n, i.val + j.val < n →
      (M * S) i j = if i.val + j.val + 1 = n then -1 else 0) :
    IsUnit (M * S) ∧
      ∃ B : Matrix (Fin n ⊕ K) (Fin n) A,
        M * B = 1 ∧ B * (M * S) = S ∧
        ∀ C : Matrix (Fin n ⊕ K) K A,
          let D := C - B * (M * C)
          M * D = 0 ∧ (fromCols S D).det = (fromCols S C).det := by
  have hdet : IsUnit (M * S).det := isUnit_det_of_antidiagonal h
  have hMB : M * (S * (M * S)⁻¹) = 1 := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet]
  refine ⟨(isUnit_iff_isUnit_det _).mpr hdet, S * (M * S)⁻¹, hMB,
    nonsing_inv_mul_cancel_right _ _ hdet, fun C => ?_⟩
  intro D
  refine ⟨?_, ?_⟩
  · show M * (C - S * (M * S)⁻¹ * (M * C)) = 0
    rw [Matrix.mul_sub, ← Matrix.mul_assoc M, hMB, Matrix.one_mul, sub_self]
  · have hcols : fromCols S D = fromCols S C * fromBlocks 1 (-((M * S)⁻¹ * (M * C))) 0 1 := by
      rw [fromCols_mul_fromBlocks]
      simp only [D, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg,
        ← Matrix.mul_assoc, neg_add_eq_sub]
    rw [hcols, det_mul, det_fromBlocks_zero₂₁, det_one, det_one, mul_one, mul_one]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
