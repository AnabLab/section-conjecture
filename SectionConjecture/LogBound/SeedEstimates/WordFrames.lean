import SectionConjecture.LogBound.SeedEstimates.FrameIncidence

/-!
# The inverse coordinate change on both copies of a band

Trmark 299–318. To read the normalized diagram on the original
coordinates, pull back along the changes of frame of its vertices.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Grid DigitWindows
open scoped Grid Alphabet

variable {L : Region} {I J U : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype U]

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem word_comp (g : Matrix J I (Word L)) (f : Matrix I U (Word L)) :
    cop (g * f) = (cop g).comp (cop f) := by
  simp only [cop, dbl_mul]
  exact AddMonoidHom.ext fun x => by simp [op_apply, mulVec_mulVec]

theorem word_one : cop (1 : Matrix I I (Word L)) = .id _ := by
  rw [cop, dbl_one]
  exact AddMonoidHom.ext fun x => by rw [op_apply, one_mulVec]; rfl

theorem word_bijective (g : GL I (Word L)) : Function.Bijective (cop g.val) := by
  have undo (u : GL I (Word L)) (x) : cop u⁻¹.val (cop u.val x) = x := by
    change ((cop u⁻¹.val).comp (cop u.val)) x = x
    rw [← word_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, word_one]
    rfl
  exact ⟨Function.LeftInverse.injective (undo g),
    fun y => ⟨cop g⁻¹.val y, by simpa only [inv_inv] using undo g⁻¹ y⟩⟩

/-- At an incidence the inverse changes intertwine the normalized
matrix with its original reading, before taking any quotient. -/
theorem word_square (g : GL J (Word L)) (M : Matrix J I (Word L)) (h : GL I (Word L)) :
    (cop g⁻¹.val).comp (cop (inFrames g M h)) = (cop M).comp (cop h⁻¹.val) := by
  rw [← word_comp, ← word_comp, inFrames, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
