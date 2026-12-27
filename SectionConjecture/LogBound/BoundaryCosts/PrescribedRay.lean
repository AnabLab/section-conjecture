import SectionConjecture.LogBound.CatalogueLevels.JointReading

/-!
# Reading the prescribed ray through the actual register change

Trrank 293–360 and trcal 153–189. If the original reference has a
specified nested chart description, compare its expression with the
one selected by the proof of ordinary depth. The comparison is after
the very permutation of the link and uses the initial common depth.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts JointPlan Realization PassiveWindows ProductDisks
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {k : ℝ} {c : GateScale k} [c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
  {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α : ℝ}
  {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]


private theorem expr_mpr {s : Seeds I M w α} {η u v : ℝ}
    (h : Physical.CentreTest s η u = Physical.CentreTest s η v)
    (q : Physical.CentreTest s η v) (e : u = v) :
    (Eq.mpr h q).expr = q.expr := by
  subst v
  rfl

namespace Link

variable {s : Seeds I M w α} {x r : c.fuel.A Z} {η : ℝ}
  (l : Link s x η) {n t : ℕ} (hr : ProbeReadings.AtDepth n t r)

/-- Recover both the permutation of the link and the expression
selected by the ordinary ray witness. -/
theorem test_expr :
    (l.test hr).expr =
      .perm l.e.toEquiv (hr.choose.expr s.J (t * ScaleCap.width)) := by
  unfold Link.test
  dsimp only
  refine (expr_mpr _ _ ?_).trans ((expr_mpr _ _ ?_).trans ?_)
  · rw [← c.fuel.A.dist_shift_shift x r (-ScaleCap.l)]
  · let q := hr.choose
    have hq : q.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = r := hr.choose_spec.2
    have he : c.fuel.A.shift r (-ScaleCap.l) = q.ray c.fuel.A 0 (t * ScaleCap.width) := by
      rw [← hq, FlagMetric.RayCharts.shift_ray, add_neg_cancel]
    rw [he]
  · change SeedExpr.perm l.e.toEquiv (hr.choose.expr (0 + s.J) (t * ScaleCap.width)) = _
    rw [zero_add]

/-- Use the expression of a specified chart for this ray. There is
no need to identify its restriction maps with those from choice. -/
theorem eval_prescribed (q : FlagMetric.RayCharts Z)
    (hq : q.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = r) :
    (SeedExpr.perm l.e.toEquiv (q.expr s.J (t * ScaleCap.width))).eval I.G =
      (l.test hr).expr.eval I.G := by
  rw [test_expr, SeedExpr.eval, SeedExpr.eval]
  have hs : 0 ≤ (t : ℝ) * ScaleCap.width := by rw [rig_width]; positivity
  have hJ : 0 ≤ 0 + s.J := by simpa using l.pos
  have eq (b : FlagMetric.RayCharts Z)
      (hb : b.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = r) :
      (b.expr s.J (t * ScaleCap.width)).eval I.G =
        thaw I.G s.J (c.fuel.A.shift r (-ScaleCap.l)) := by
    have h := b.eval_thaw I.G hJ hs
    rw [zero_add] at h
    rw [h, ← hb, FlagMetric.RayCharts.shift_ray, add_neg_cancel]
  rw [eq q hq, eq hr.choose hr.choose_spec.2]

/-- A specified presentation of an ordinary ray, with its actual
restriction maps. The depth is fixed by the original list. -/
structure Presentation {A : Arena} {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
    (n t : ℕ) (r : A X) where
  chart : FlagMetric.RayCharts X
  depth : chart.depth = n
  ray : chart.ray A ScaleCap.l (t * ScaleCap.width) = r

variable (p : Presentation n t r)

include p in
/-- The expression on the prescribed charts, with the original final
scalar of the link. Its value proof uses the ordinary ray identity. -/
def onRay :
    {b : Physical.CentreTest s η (dist x r / (ScaleCap.width * √(Real.log k))) // b.y = l.v} :=
  let h : ProbeReadings.AtDepth n t r := ⟨p.chart, p.depth, p.ray⟩
  ⟨{ l.test h with
      expr := .perm l.e.toEquiv (p.chart.expr s.J (t * ScaleCap.width))
      value := (l.eval_prescribed h p.chart p.ray).trans (l.test h).value }, l.test_y h⟩

/-- Exact chart order, with the original shift and register change. -/
theorem onRay_expr :
    (l.onRay p).val.expr = .perm l.e.toEquiv (p.chart.expr s.J (t * ScaleCap.width)) := rfl

/-- Read off the form independently of which flag charts present the ray. -/
theorem onRay_form :
    (l.onRay p).val.expr.form =
      .perm (FlagMetric.RayCharts.form s.J (t * ScaleCap.width) n) := by
  rw [onRay_expr]
  change ResidueForm.perm (p.chart.expr s.J (t * ScaleCap.width)).form = _
  rw [FlagMetric.RayCharts.expr_form, p.depth]

end Link
end
end SectionConjecture.LogBound
