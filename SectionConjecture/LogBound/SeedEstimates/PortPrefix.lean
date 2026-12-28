import SectionConjecture.LogBound.SeedEstimates.TuplePorts
import SectionConjecture.LogBound.SeedEstimates.IssuedReturn

/-!
# Compare two limiting frames through the corrected prefixes

Trmark 189–211. Lift the arithmetic return with the prescribed
rays at both ends. Changing the source ray contributes on the
right and changing the destination ray contributes on the left.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Transport Period Matrix HodgeBounds HodgeBounds.FourierGates
open RootedSweep

namespace SectionPorts

variable {H : Hall} {O : VariationTuple} [Tangent.Current]
    (d : SectionPorts H O) (q : EmbeddingReturn H)
    (a : Origin (withArcs O (d.arcs q.x))) (b : Origin (withArcs O (d.arcs q.y)))

/-- The projected route on the two specified corrected families. -/
def between : O.Route a.mark b.mark :=
  fun j => (O.B j).edge.up (a.runs j) (b.runs j) (q.pass (d.face j)).route

theorem prefix_square {I : Type} [Fintype I] [DecidableEq I] (V : TensorPresentation O I) :
    V.tr (d.between q a b) * V.tr a.prefix = V.tr b.prefix * V.tr (d.route q) := by
  refine (V.tr_then a.prefix (d.between q a b)).symm.trans
    (Eq.trans ?_ (V.tr_then (d.route q) b.prefix))
  apply congrArg V.tr
  funext j
  let r := (q.pass (d.face j)).route
  have e := (O.B j).edge.up_trans (d.arcs q.x j).runs (a.runs j) (b.runs j) (.refl _) r
  have f := (O.B j).edge.up_trans (d.arcs q.x j).runs (d.arcs q.y j).runs
    (b.runs j) r (.refl _)
  erw [Site.FPath.refl_trans] at e
  erw [Site.FPath.trans_refl] at f
  exact e.symm.trans f

/-- Identify the zero turn actually retained by the recursive frame
construction, including the prescribed prefixes on the line. -/
theorem issued_square {I : Type} [Fintype I] [DecidableEq I] (V : TensorPresentation O I)
    {U : EmbeddingReturn H → PointComparison I}
    (tr : Motion.liftTurn (V.tr (d.route q)) = (U q).move 0)
    {p : EmbeddingReturn H} {x : ℤ → GL I ℤ_[2]} (hx : Motion.Shows U 1 p q x) :
    V.tr (d.route q) = x 0 ∧ V.tr (d.between q a b) * V.tr a.prefix = V.tr b.prefix * x 0 := by
  have t : V.tr (d.route q) = x 0 :=
    ArithmeticSystem.Integral.up_injective (tr.trans (original_zero hx).symm)
  exact ⟨t, (d.prefix_square q a b V).trans (congrArg (V.tr b.prefix * ·) t)⟩

end SectionPorts

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
