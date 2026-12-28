import SectionConjecture.LogBound.SeedEstimates.NodeFrame
import SectionConjecture.LogBound.SeedEstimates.LegFrames

/-!
# Marked changes of basis on the two arms

Addendum, Proposition "The moving system" (M3). In the prescribed tensor
order, the first arm contributes its ordinary frame and the second arm
its dual. Factoring out the two periods therefore gives one bounded
change of basis for the pair.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open Matrix
open scoped Kronecker

variable {R : Type} [CommRing R] {m n k : ℕ} (t : Fin k ≃ Fin m × Fin n)

/-- The tensor of the first frame with the dual of the second, in order `t`. -/
noncomputable def pairMatrix (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin k) (Fin k) R :=
  (A ⊗ₖ (B⁻¹).transpose).submatrix t t

/-- The period changes can be taken outside the paired frame. -/
theorem pairMatrix_mul (A A' : Matrix (Fin m) (Fin m) R) (B B' : Matrix (Fin n) (Fin n) R) :
    pairMatrix t (A * A') (B * B') = pairMatrix t A B * pairMatrix t A' B' := by
  unfold pairMatrix
  rw [Matrix.mul_inv_rev, transpose_mul, mul_kronecker_mul, submatrix_mul_equiv]

private theorem pairMatrix_left_inverse {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin n) (Fin n) R} (hA : IsUnit A) (hB : IsUnit B) :
    pairMatrix t A⁻¹ B⁻¹ * pairMatrix t A B = 1 := by
  rw [← pairMatrix_mul, nonsing_inv_mul A ((isUnit_iff_isUnit_det _).mp hA),
    nonsing_inv_mul B ((isUnit_iff_isUnit_det _).mp hB)]
  rw [pairMatrix, inv_one, transpose_one, one_kronecker_one, submatrix_one_equiv]

/-- The paired matrix is a unit, also for formal frames over the base ring. -/
theorem pairMatrix_unit {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (pairMatrix t A B) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse (pairMatrix_left_inverse t hA hB))

/-- Inverting the two changes of basis inverts the paired change. -/
theorem pairMatrix_inv {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : IsUnit A) (hB : IsUnit B) : (pairMatrix t A B)⁻¹ = pairMatrix t A⁻¹ B⁻¹ :=
  Matrix.inv_eq_left_inv (pairMatrix_left_inverse t hA hB)

/-- The common bound for both arms gives its square for the pair and its inverse. -/
theorem pairMatrix_bounds {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    {K : ℝ} (hA : IsUnit A) (hB : IsUnit B)
    (ha : ∀ i j, ‖A i j‖ ≤ K) (hai : ∀ i j, ‖A⁻¹ i j‖ ≤ K)
    (hb : ∀ i j, ‖B i j‖ ≤ K) (hbi : ∀ i j, ‖B⁻¹ i j‖ ≤ K) :
    (∀ i j, ‖pairMatrix t A B i j‖ ≤ K * K) ∧
    (∀ i j, ‖(pairMatrix t A B)⁻¹ i j‖ ≤ K * K) := by
  have bound {a b : ℂ} (hu : ‖a‖ ≤ K) (hv : ‖b‖ ≤ K) : ‖a * b‖ ≤ K * K := by
    rw [norm_mul]
    exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  refine ⟨fun i j => bound (ha (t i).1 (t j).1) (hbi (t j).2 (t i).2), ?_⟩
  rw [pairMatrix_inv t hA hB, pairMatrix,
    nonsing_inv_nonsing_inv B ((isUnit_iff_isUnit_det _).mp hB)]
  exact fun i j => bound (hai (t i).1 (t j).1) (hb (t j).2 (t i).2)

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
