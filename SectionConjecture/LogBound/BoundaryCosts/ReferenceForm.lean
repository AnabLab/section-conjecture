import SectionConjecture.LogBound.BoundaryCosts.Link

/-!
# The form of the installed joint reference

After recentering by the lower grid temperature, the initial tile of
the test depends only on the common invoice depth. The successive
temperatures depend only on the reading time and chart depth.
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

private theorem centreTest_mpr_form {s : Seeds I M w α} {η u v : ℝ}
    (h : Physical.CentreTest s η u = Physical.CentreTest s η v)
    (q : Physical.CentreTest s η v) (e : u = v) :
    (Eq.mpr h q).expr.form = q.expr.form := by
  subst v
  rfl

/-- The last permutation is the identification of the paired register.
The width list underneath it is already fixed before either chart is chosen. -/
theorem Link.test_form {s : Seeds I M w α} {x r : c.fuel.A Z} {η : ℝ}
    (l : Link s x η) {n t : ℕ} (hr : ProbeReadings.AtDepth n t r) :
    (l.test hr).expr.form =
      .perm (FlagMetric.RayCharts.form s.J (t * ScaleCap.width) n) := by
  unfold Link.test
  dsimp only
  refine (centreTest_mpr_form _ _ ?_).trans ((centreTest_mpr_form _ _ ?_).trans ?_)
  · rw [← c.fuel.A.dist_shift_shift x r (-ScaleCap.l)]
  · let q := hr.choose
    have hq : q.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = r := hr.choose_spec.2
    have he : c.fuel.A.shift r (-ScaleCap.l) = q.ray c.fuel.A 0 (t * ScaleCap.width) := by
      rw [← hq, FlagMetric.RayCharts.shift_ray, add_neg_cancel]
    rw [he]
  · change ResidueForm.perm (hr.choose.expr (0 + s.J) (t * ScaleCap.width)).form = _
    rw [FlagMetric.RayCharts.expr_form, hr.choose_spec.1, zero_add]

end
end SectionConjecture.LogBound
