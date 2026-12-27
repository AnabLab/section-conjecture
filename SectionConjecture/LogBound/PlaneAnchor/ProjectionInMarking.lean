import SectionConjecture.LogBound.PlaneAnchor.LimitColumns

/-!
# Projected period matrices in a new marking

This file proves the change-of-marking identity for the projected Hom period matrix,
as in C2.13 of the plan on issue #2721 and issue #3600.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitColumns

open Matrix
open scoped Kronecker

/-- Compute the projected Hom period matrix in the continued Betti marking.
The logarithm D and the corrected period matrix on the right are in
the same marking, and the Legendre basis stays fixed. -/
theorem projection_in_marking {n : Type} [Fintype n] [DecidableEq n]
    (A D : Matrix n n ℚ) (g : GL n ℚ) (hd : g.val * A * g.inv = D)
    (j k : Fin 2 → ℚ) (a : ℚ)
    (U : Matrix n n ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (g.val * projection A j k a).map (algebraMap ℚ ℂ) * (U ⊗ₖ V) =
      projection (D.map (algebraMap ℚ ℂ)) (fun i => (j i : ℂ)) (fun i => (k i : ℂ)) (a : ℂ) *
        ((g.val.map (algebraMap ℚ ℂ) * U) ⊗ₖ V) := by
  have hD : D * g.val = g.val * A := by
    rw [← hd, Matrix.mul_assoc, g.inv_val, Matrix.mul_one]
  have hDℂ : D.map (algebraMap ℚ ℂ) * g.val.map (algebraMap ℚ ℂ) =
      g.val.map (algebraMap ℚ ℂ) * A.map (algebraMap ℚ ℂ) := by
    simpa only [Matrix.map_mul] using
      congrArg (fun M : Matrix n n ℚ => M.map (algebraMap ℚ ℂ)) hD
  rw [Matrix.map_mul, map_projection]
  simp only [projection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, onLine_kronecker]
  rw [← Matrix.mul_assoc (D.map (algebraMap ℚ ℂ)), hDℂ, Matrix.mul_assoc]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.LimitColumns
