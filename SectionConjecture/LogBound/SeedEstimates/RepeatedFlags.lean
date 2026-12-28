import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import SectionConjecture.LogBound.SeedCategory
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# The two flag comparisons for a repeated quotient

For doubt 12, trmark 7–18 and 49–58. Use the given agreement at the
chosen mark. The Laurent image enters the active slot before specialization.
Strictness of the rational map on the Hodge structures determines the
dormant slot and weight. The cleared central row uses the target period.
All comparisons here are at individual marks. No estimate between two
marks or analytic continuation of their flags is asserted.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.RepeatedCut

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push push_mul pairTape push_pair)
open SectionConjecture.LogBound.SeedCategory (sp_plus)
open scoped LaurentSeries

variable {R P : Type} [CommRing R] {i j : FI}
    {X : P → PointComparison i} {Y : P → PointComparison j}
    {φ : P → R →+* ℂ} {f : Arrow R i j}

/-- Strictness at all returns for the same rational matrix. -/
theorem image_weight (h : f.agrees φ X Y) (e : Function.Surjective f.betti.mulVec)
    {W : ModuleFlag ℚ i} (w : WeightAt X W) : WeightAt Y (W.map f.betti) := by
  intro p k
  rw [ModuleFlag.scale_map]
  change ((W.vecScale (Rat.castHom ℂ)) k).map _ = _
  rw [w p k]
  exact (h p).M.triple.strictW_surj (X p).M.opposed (Y p).M.opposed
    ((surjective_mulVec_map_iff ..).mpr e) (-k)

variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype T] [DecidableEq T]

/-- The comparison of a cleared central map extends to its row with
the identity on the designated target. -/
theorem central_row {X : PointComparison I} {Y : PointComparison T}
    {g : Matrix T I ℚ} {G : Matrix T I ℂ} (h : X.Agree Y g G) :
    Y.P.val * fromCols G (1 : Matrix T T ℂ) =
      (fromCols g (1 : Matrix T T ℚ)).map (algebraMap ℚ ℂ) * (X.sum Y).P.val := by
  rw [mul_fromCols, fromCols_map, Matrix.map_one _ (map_zero _) (map_one _),
    PointComparison.sum, glSum_val, fromCols_mul_fromBlocks, h.P]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add]

/-- The active table on the original three factors. The two equal
arguments are present at distinct positions of the ordered sum. -/
theorem active {Y : PointComparison J} {Z : PointComparison T}
    (b : Matrix ((J ⊕ J) ⊕ T) ((J ⊕ J) ⊕ T) ℂ)
    (F : ModuleFlag ℂ⸨X⸩ J) (G : ModuleFlag ℂ⸨X⸩ T) :
    push (b * ((Y.sum Y).sum Z).P.val) ((F.plus F).plus G).sp =
      push b ((ModuleFlag.plus (push Y.P.val F.sp) (push Y.P.val F.sp)).plus
        (push Z.P.val G.sp)) := by
  rw [sp_plus, sp_plus, push_mul]
  change push b (push (fromBlocks (fromBlocks Y.P.val 0 0 Y.P.val) 0 0 Z.P.val)
    (pairTape (pairTape F.sp F.sp) G.sp)) = _
  rw [push_pair, push_pair]
  rfl

/-- The dormant table is the Hodge filtration at the identical mark.
In particular it does not use the specialization of the active input. -/
theorem dormant {X : PointComparison I} {Y : PointComparison J} {Z : PointComparison T}
    {f : Matrix J I ℚ} {F : Matrix J I ℂ} (h : X.Agree Y f F)
    (e : Function.Surjective f.mulVec) (b : Matrix ((J ⊕ J) ⊕ T) ((J ⊕ J) ⊕ T) ℂ) :
    let w : ModuleFlag ℂ J := push (f.map (algebraMap ℚ ℂ)) X.M.F
    push b ((Y.sum Y).sum Z).M.F = push b ((w.plus w).plus Z.M.F) := by
  intro w
  have eq : w = Y.M.F := funext fun k =>
    h.M.triple.strictF_surj X.M.opposed Y.M.opposed ((surjective_mulVec_map_iff ..).mpr e) k
  rw [eq]
  rfl

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.RepeatedCut
