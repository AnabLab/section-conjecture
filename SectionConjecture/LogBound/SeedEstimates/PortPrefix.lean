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

/-- The same change of prefix applies to an arithmetic return and
to the subsequent passive path. -/
theorem prefix_along {x y : H.Mark}
    (s : Origin (withArcs O (d.arcs x))) (t : Origin (withArcs O (d.arcs y)))
    {I : Type} [Fintype I] [DecidableEq I] (V : TensorPresentation O I)
    (r : ∀ j, Tangent.Route (d.arcs x j).base.toRingHom (d.arcs y j).base.toRingHom) :
    let g : O.Route s.mark t.mark := fun j => (O.B j).edge.up (s.runs j) (t.runs j) (r j)
    let f : O.Route (d.home x) (d.home y) := fun j =>
      (O.B j).edge.up (d.arcs x j).runs (d.arcs y j).runs (r j)
    V.tr g * V.tr s.prefix = V.tr t.prefix * V.tr f := by
  intro g f
  refine (V.tr_then s.prefix g).symm.trans (Eq.trans ?_ (V.tr_then f t.prefix))
  apply congrArg V.tr
  funext j
  have i := (O.B j).edge.up_trans (d.arcs x j).runs (s.runs j) (t.runs j) (.refl _) (r j)
  have k := (O.B j).edge.up_trans (d.arcs x j).runs (d.arcs y j).runs
    (t.runs j) (r j) (.refl _)
  erw [Site.FPath.refl_trans] at i
  erw [Site.FPath.trans_refl] at k
  exact i.symm.trans k

theorem prefix_square {I : Type} [Fintype I] [DecidableEq I] (V : TensorPresentation O I) :
    V.tr (d.between q a b) * V.tr a.prefix = V.tr b.prefix * V.tr (d.route q) :=
  d.prefix_along a b V (fun j => (q.pass (d.face j)).route)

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
