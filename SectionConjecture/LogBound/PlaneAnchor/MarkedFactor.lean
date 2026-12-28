import SectionConjecture.LogBound.PlaneAnchor.LinkFrame
import SectionConjecture.LogBound.PlaneAnchor.SectionArithmetic

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix
open scoped Kronecker

/-- The actual changes of marking carry the collapsed classes and invariant
column into the coordinates used by the Hom projection. -/
theorem marked_factor {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    (F : LinkFrame n) (B : GL n ℚ) (C : GL (Fin 2) ℚ) (Z I : Matrix n c ℚ)
    (l : Fin 2 → ℚ) (N : Matrix n n ℚ)
    (hN : F.g.val * (F.D.val - 1) * F.g.inv = N)
    (hI : F.g.val * (B.val * Z) = I) (hl : C.val *ᵥ l = F.j)
    (hz : N * I = 0) :
    F.β B C * (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) = I * SectionFrame.onLine l := by
  have hC : C.inv *ᵥ F.j = l := by
    rw [← hl, mulVec_mulVec, C.inv_val, one_mulVec]
  have hcorr : F.g.val * ((F.D.val - 1) * (B.val * Z)) = 0 := by
    rw [← hz, ← hN, ← hI]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.g.inv, F.g.inv_val, Matrix.one_mul]
  show F.g.val * LimitColumns.projection (F.D.val - 1) F.j F.k F.a * (B.val ⊗ₖ C.invᵀ) *
      (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) = I * LimitColumns.onLine l
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
    LimitColumns.projection, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc (F.D.val - 1),
    LimitColumns.onLine_kronecker, LimitColumns.onLine_kronecker, transpose_transpose, hC,
    Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc (F.D.val - 1),
    ← Matrix.mul_assoc F.g.val ((F.D.val - 1) * (B.val * Z)), hcorr, Matrix.zero_mul,
    smul_zero, add_zero, ← Matrix.mul_assoc, hI]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
