import SectionConjecture.LogBound.TraceCharts.IntertwinedArrows
import SectionConjecture.LogBound.SeedEstimates.SeatOpening

/-!
# The opening in the two frames of the joint desk

Trmark 194–211, 299–318. The hot and seed coordinates are compared
on one transport of the joint point. The seed frame can use another
index type. Only its rows are renamed in the matrix of the opening.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Grid Transport Matrix
open SeedEstimates.CircleSeed SeedEstimates.CircleSeed.GeometricTree

section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {k n m : ℕ} (a : k ≤ n) (b : k ≤ m) (ι : J ≃ I)

omit [DecidableEq J] in
/-- Left multiplication in the seed frame reindexes both of its
indices. The opening itself only changes its rows. -/
private theorem seed_rows (U R : GL I (ZMod (2 ^ k))) :
    U.val.submatrix ι ι * R.val.submatrix ι id = (U * R).val.submatrix ι id := by
  rw [← Matrix.submatrix_mul _ _ _ _ _ ι.bijective, Units.val_mul]

omit [Fintype J] [DecidableEq J] in
/-- Right multiplication stays in the original hot frame. -/
private theorem hot_columns (B T : GL I (ZMod (2 ^ k))) :
    B.val.submatrix ι id * T.val = (B * T).val.submatrix ι id := by
  rw [← Matrix.submatrix_id_id T.val, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  rfl

/-- Read the actual desk matrix in the original hot index. Its
inverse exists because both ends and the full opening are units. -/
theorem opening_of_comparisons (B T U : GL I (ZMod (2 ^ k)))
    (t : GL I (ZMod (2 ^ n))) (u : GL J (ZMod (2 ^ m)))
    (ht : reduce a t = T) (hu : (reduce b u).val = U.val.submatrix ι ι) :
    (reduce b u⁻¹).val * B.val.submatrix ι id * (reduce a t).val =
      (U⁻¹ * B * T).val.submatrix ι id := by
  have cancel (X : Matrix J I (ZMod (2 ^ k))) :
      (reduce b u⁻¹).val * ((reduce b u).val * X) = X := by
    rw [map_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  refine Eq.trans ?_ (cancel ((U⁻¹ * B * T).val.submatrix ι id))
  rw [ht, hu, seed_rows, ← mul_assoc U, ← mul_assoc U, mul_inv_cancel, one_mul,
    ← hot_columns, Matrix.mul_assoc]

/-- Reindex a normalized incidence at both ends of its seed change.
The hot change acts by its inverse. -/
theorem opening_of_normalization (R T U V : GL I (ZMod (2 ^ k)))
    (t : GL I (ZMod (2 ^ n))) (u : GL J (ZMod (2 ^ m)))
    (ht : reduce a t = T) (hu : (reduce b u).val = U.val.submatrix ι ι)
    (norm : frameChange a b t u (R.val.submatrix ι id) = V.val.submatrix ι id) :
    U * R * T⁻¹ = V := by
  rw [frameChange, map_inv, ht, hu, seed_rows, hot_columns] at norm
  apply Units.ext
  ext i j
  simpa only [Units.val_mul, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq]
    using congrArg (fun X => X (ι.symm i) j) norm

end

end SectionConjecture.LogBound.TraceCharts
