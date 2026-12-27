import SectionConjecture.LogBound.BoundaryCosts.Link

/-!
# A centre test with prescribed kernel charts

Trcal 153–189 and trwindow 118–133. Evaluate a fixed list of
quotient charts at the ordinary reference point. Translating both
operands changes the reading proof and keeps the expression itself.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts JointPlan ProductDisks
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped Alphabet

local instance chartTestSky : InterpolationSystem := recovery.sky
local instance chartTestLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance chartTestFacts : Arena.Facts := Arena.Facts.holds

variable {k α ε : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
    {x z : c.fuel.A Z} (l : Link s x ε) {t : ℕ}
    (q : FlagMetric.RayCharts Z) (hq : q.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = z)

/-- Construct the reading with this particular chart. Equality of the
ray with the reference point is needed only for the distance bound. -/
def Link.testAt :
    Physical.CentreTest s ε (dist x z / (ScaleCap.width * √(Real.log k))) := by
  have hs : 0 ≤ (t : ℝ) * ScaleCap.width := by rw [rig_width]; positivity
  have hJ : 0 ≤ 0 + s.J := by simpa using l.pos
  have hu := q.caps_ray I.G 0 hs
  let test := Physical.CentreTest.of_reading (s := s) l.e _ _ l.v _
    (q.eval_thaw I.G hJ hs) hJ l.moving l.transported hu.choose_spec l.pair
  refine { test with reading := ?_ }
  rw [← c.fuel.A.dist_shift_shift x z (-ScaleCap.l), ← hq,
    FlagMetric.RayCharts.shift_ray, add_neg_cancel]
  exact test.reading

namespace PriceChange

/-- The seed sees the actual list of charts, even if several lists
have the same ray at the chosen price system. -/
theorem link_testAt_expr :
    (l.testAt q hq).expr = .perm l.e.toEquiv (q.expr (0 + s.J) (t * ScaleCap.width)) :=
  rfl

/-- Specialize the chart depth to the depth specified by the menu. -/
theorem link_testAt_form {n : ℕ} (hd : q.depth = n) :
    (l.testAt q hq).expr.form = .perm (FlagMetric.RayCharts.form s.J (t * ScaleCap.width) n) := by
  rw [link_testAt_expr, SeedExpr.form, FlagMetric.RayCharts.expr_form, hd, zero_add]

end PriceChange

end
end SectionConjecture.LogBound
