import SectionConjecture.LogBound.SeedEstimates.PlanGraph

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5
open scoped LaurentSeries Grid Alphabet

theorem joinBands_frames (L : Region) (i j : FI)
    (g : GL i.α (Word L)) (h : GL j.α (Word L)) :
    (cop (glSum (g, h)).val).comp (joinBands L i j) =
      (joinBands L i j).comp ((cop g.val).prodMap (cop h.val)) := by
  have mul {I J H : Type} [Fintype I] [Fintype J] (A : Matrix H J (Word L))
      (B : Matrix J I (Word L)) : cop (A * B) = (cop A).comp (cop B) := by
    refine AddMonoidHom.ext fun x => ?_
    rw [cop, cop, cop, dbl_mul, AddMonoidHom.comp_apply, op_apply, op_apply, op_apply,
      Matrix.mulVec_mulVec]
  have left : (cop (glSum (g, h)).val).comp (copZ L (matInl i.α j.α ℤ)) =
      (copZ L (matInl i.α j.α ℤ)).comp (cop g.val) := by
    rw [copZ_eq, dropZ, map_matInl, ← mul, ← mul, glSum_val, msq_matInl g.val h.val]
  have right : (cop (glSum (g, h)).val).comp (copZ L (matInr i.α j.α ℤ)) =
      (copZ L (matInr i.α j.α ℤ)).comp (cop h.val) := by
    rw [copZ_eq, dropZ, map_matInr, ← mul, ← mul, glSum_val, msq_matInr g.val h.val]
  rw [joinBands, AddMonoidHom.comp_coprod, left, right]
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
