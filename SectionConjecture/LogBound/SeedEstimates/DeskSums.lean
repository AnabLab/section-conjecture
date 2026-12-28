import SectionConjecture.LogBound.SeedEstimates.DeskArrows

/-!
# A sum vertex transports by the block sum of its summands

Trmark 188–211. At a plus node the reading uses the block sum of the two
children's frame changes. Any integral system in the summed basis has, on
every arithmetic path, the block sum of the two children's integral
transports. This holds for every choice of the three integral vertices.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Motion

variable {H : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {U : EmbeddingReturn H → PointComparison I} {V : EmbeddingReturn H → PointComparison J}
    {g : GL I ℚ} {h : GL J ℚ}

/-- The integral transport of a sum vertex is the block sum of the
integral transports of its summands, on every arithmetic path. -/
theorem IntegralVertex.trZ_sum (a : IntegralVertex U g) (b : IntegralVertex V h)
    (c : IntegralVertex (fun q => (U q).sum (V q)) (glSum (g, h)))
    (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    c.integral.trZ s t r = glSum (a.integral.trZ s t r, b.integral.trZ s t r) := by
  obtain ⟨q, eq⟩ := route_return s t r
  have ha := (a.integral.up_trZ s t r).trans ((eq a.system).trans (a.moves q))
  have hb := (b.integral.up_trZ s t r).trans ((eq b.system).trans (b.moves q))
  have hc := (c.integral.up_trZ s t r).trans ((eq c.system).trans (c.moves q))
  apply ArithmeticSystem.Integral.up_injective
  exact hc.trans (Motion.sum_turn g h (U q) (V q) 0 ha hb).symm

/-- The same identity on matrices: the two diagonal blocks, in order. -/
theorem IntegralVertex.trZ_sum_val (a : IntegralVertex U g) (b : IntegralVertex V h)
    (c : IntegralVertex (fun q => (U q).sum (V q)) (glSum (g, h)))
    (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    (c.integral.trZ s t r).val =
      fromBlocks (a.integral.trZ s t r).val 0 0 (b.integral.trZ s t r).val := by
  rw [IntegralVertex.trZ_sum a b c s t r, glSum_val]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
