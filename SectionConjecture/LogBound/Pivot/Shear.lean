import SectionConjecture.LogBound.Pivot.Reduction
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.Composition

/-!
# Unipotent changes of the output blocks

Lemma 22.2 (`lem:pivot`). The off-diagonal block may be any
matrix, including the product of a final permutation and a projection.
Compute the determinant on the full space of scalar rows.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

variable {I X K : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [CommRing K]

section
variable {R : Type} [Ring R]

private theorem undo (i j : I) (h : i ≠ j) (z : R) :
    (1 + single i j z) * (1 + single i j (-z)) = (1 : Matrix I I R) := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
    single_mul_single_of_ne _ _ _ _ h.symm, add_zero, add_assoc, ← single_add, add_neg_cancel,
    single_zero, add_zero]

/-- Add the second output, acted on by z, to the first output. -/
def shear (i j : I) (h : i ≠ j) (z : R) : (Matrix I I R)ˣ where
  val := 1 + single i j z
  inv := 1 + single i j (-z)
  val_inv := undo i j h z
  inv_val := by simpa only [neg_neg] using undo i j h (-z)

end

/-- Write the added matrix as a product in which reversing the
factors gives zero. This works for arbitrary output labels. -/
theorem det_shear (i j : I) (h : i ≠ j) (Z : Matrix X X K) :
    (compRingEquiv I X K (shear i j h Z).val).det = 1 := by
  let E := single i i (1 : Matrix X X K)
  let S := single i j Z
  have he : E * S = S := by
    unfold E S
    rw [single_mul_single_same, one_mul]
  have hz : S * E = 0 := single_mul_single_of_ne _ _ _ _ h.symm _
  let f := compRingEquiv I X K
  change (f (1 + S)).det = 1
  rw [map_add, map_one, ← he, map_mul, det_one_add_mul_comm, ← map_mul, hz, map_zero,
    add_zero, det_one]

/-- The determinant correction of the full change of rows is
identical for both signs. -/
theorem det_change {J : Type} (F : Frame (Matrix X X K) I J)
    (H : (Matrix I I (Matrix X X K))ˣ) (i j : I) (h : i ≠ j) (Z : Matrix X X K) :
    (compRingEquiv I X K (F.change H (shear i j h Z)).val).det =
      (compRingEquiv I X K (F.change H 1).val).det := by
  have he : (compRingEquiv I X K (shear i j h Z).inv).det = 1 :=
    det_shear i j h (-Z)
  change (compRingEquiv I X K ((F.Q.inv * H.inv) * (shear i j h Z).inv)).det =
    (compRingEquiv I X K ((F.Q.inv * H.inv) * 1)).det
  rw [mul_one, map_mul, det_mul, he, mul_one]

end
end SectionConjecture.LogBound.Pivot
