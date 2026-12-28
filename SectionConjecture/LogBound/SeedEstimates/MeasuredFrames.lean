import SectionConjecture.LogBound.SeedEstimates.ChartSquare
import SectionConjecture.LogBound.SeedEstimates.IssuedBetti

/-!
# The measured arrow in the chosen vertex frames

Trmark 298–318 and trcal 114–189. Change the right factors of
the two phase maps. The actual flags, costs and real gauges are
untouched. The matrix on the right of the resulting square is the
one used for the issued integer numerator.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid ValuedLattice

variable {R : Type} {i j : FI} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Write the same change in the frame selected for this stage. -/
def inOrder (e : i.α ≃ I) (g : GL i.α ℚ) : GL I ℚ :=
  Units.map (Matrix.reindexRingEquiv ℚ e).toMonoidHom g

/-- The change in the statement of the arrow is exactly the change
of its ordered matrix, on both sides. -/
theorem Arrow.framed_at (f : Arrow R i j) (g : GL i.α ℚ) (h : GL j.α ℚ)
    (e : i.α ≃ I) (q : j.α ≃ J) (r : Matrix J I ℚ) (same : r.submatrix q e = f.betti) :
    ((inOrder q h).val * r * (inOrder e g)⁻¹.val).submatrix q e = (f.framed g h).betti := by
  rw [← submatrix_mul_equiv _ _ _ e _, ← submatrix_mul_equiv _ _ _ q _, same]
  have he : (inOrder e g)⁻¹.val.submatrix e e = g⁻¹.val := by
    ext a b
    change g⁻¹.val (e.symm (e a)) (e.symm (e b)) = _
    simp
  have hq : (inOrder q h).val.submatrix q q = h.val := by
    ext a b
    change h.val (q.symm (q a)) (q.symm (q b)) = _
    simp
  rw [he,hq]
  rfl

variable [M : World] [Arith M] [BandRules M]

local notation "rat" => Rat.castHom (★ℚ_[2])

/-- Only the source side of the observed moves is expressed in the
recursive bases. The moving side still uses r in the geometric frames. -/
theorem framed_motion (g : GL I ℚ) (h : GL J ℚ) (r : Matrix J I ℚ)
    (G : GL I (★ℚ_[2])) (H : GL J (★ℚ_[2]))
    (sq : r.map rat * G.val = H.val * r.map rat) :
    r.map rat * (G * (GeneralLinearGroup.map rat g)⁻¹).val =
      (H * (GeneralLinearGroup.map rat h)⁻¹).val * (h.val * r * g⁻¹.val).map rat := by
  rw [Matrix.map_mul, Matrix.map_mul, Units.val_mul, Units.val_mul, ← map_inv, ← map_inv]
  change r.map rat * (G.val * g⁻¹.val.map rat) =
    H.val * h⁻¹.val.map rat * (h.val.map rat * r.map rat * g⁻¹.val.map rat)
  rw [← Matrix.mul_assoc, sq, Matrix.mul_assoc H.val (h⁻¹.val.map rat),
    Matrix.mul_assoc (h.val.map rat), ← Matrix.mul_assoc (h⁻¹.val.map rat),
    ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
    Matrix.mul_assoc]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
