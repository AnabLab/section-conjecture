import SectionConjecture.LogBound.PlaneAnchor.LimitFrame
import SectionConjecture.LogBound.PlaneAnchor.LimitColumns

/-!
# Comparing the two quotient frames in tensor coordinates

The complex Hom comparison takes f to U f V⁻¹. Use the original Legendre
columns at the source and the marked monodromy basis at the target. On
the central columns the only surviving factor is the scale of the
invariant Legendre generator.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitComparison

open Matrix LimitFrame LimitColumns
open scoped Kronecker

variable {F n m : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- Intertwining on the two factors gives the residue identity for Hom. -/
theorem intertwine (A R U : Matrix n n F) (L : Matrix (Fin 2) (Fin 2) F)
    (V : (Matrix (Fin 2) (Fin 2) F)ˣ) (b t : F)
    (hU : A * U = t • (U * R)) (hV : L * V.val = t • (V.val * leg b)) :
    homLog A L * (U ⊗ₖ V.invᵀ) = t • ((U ⊗ₖ V.invᵀ) * res R b) := by
  have e : V.inv * L = t • (leg b * V.inv) := by
    calc
      _ = V.inv * (L * V.val) * V.inv := by
        rw [Matrix.mul_assoc _ (L * V.val), Matrix.mul_assoc L, V.val_inv, Matrix.mul_one]
      _ = _ := by
        rw [hV, Matrix.mul_smul, ← Matrix.mul_assoc, V.inv_val, Matrix.one_mul, Matrix.smul_mul]
  rw [homLog, res, Matrix.sub_mul, Matrix.mul_sub, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  rw [Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hU, ← transpose_mul, e,
    transpose_smul, transpose_mul, smul_kronecker, kronecker_smul, smul_sub]

/-- The projected comparison in the actual marking annihilates the residue. -/
theorem kill (A R U : Matrix n n F) (L : Matrix (Fin 2) (Fin 2) F)
    (V : (Matrix (Fin 2) (Fin 2) F)ˣ) {b t : F}
    (hU : A * U = t • (U * R)) (hV : L * V.val = t • (V.val * leg b)) (ht : t ≠ 0)
    {j k : Fin 2 → F} {a : F} (sq : A ^ 2 = 0) (h : IsUnit (frame j k))
    (ha : a ≠ 0) (hj : L *ᵥ j = 0) (hk : L *ᵥ k = a • j) :
    projection A j k a * (U ⊗ₖ V.invᵀ) * res R b = 0 :=
  kills R b ht (columns sq h ha hj hk).kill (intertwine A R U L V b t hU hV)

theorem read_put (j : Fin 2 → F) (r : Fin 2) :
    onLine j * put F n r = j r • (1 : Matrix n n F) := by
  ext i k
  rw [mul_put]
  simp [onLine, one_apply]

/-- The de Rham map into the quotient uses the reciprocal of the scale
from the calibrated invariant line. Here C is the corrected matrix of
central representatives and U C is its period matrix after collapse. -/
theorem central (A U : Matrix n n F) (V : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (C : Matrix n m F) (hC : A * (U * C) = 0)
    (j k : Fin 2 → F) (a b : F) {c : F} (hc : c ≠ 0)
    (hj : V.val *ᵥ (c • ![-b, 1]) = j) :
    projection A j k a * (U ⊗ₖ V.invᵀ) * put F n 1 * (c⁻¹ • C) = U * C := by
  have e : V.inv *ᵥ j = c • ![-b,1] := by
    rw [← hj, mulVec_mulVec, V.inv_val, one_mulVec]
  have eq (u : Fin 2 → F) :
      onLine u * (U ⊗ₖ V.invᵀ) * put F n 1 * C =
        (V.inv *ᵥ u) 1 • (U * C) := by
    rw [onLine_kronecker, transpose_transpose, Matrix.mul_assoc U, read_put,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [Matrix.mul_smul, projection, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, eq,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc A,
    Matrix.mul_assoc A, Matrix.mul_assoc A, eq, Matrix.mul_smul, hC, e]
  simp [smul_smul, hc]

end SectionConjecture.LogBound.PlaneAnchor.LimitComparison
