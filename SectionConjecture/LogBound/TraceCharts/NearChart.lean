import SectionConjecture.LogBound.TraceCharts.ChartEvaluation
import SectionConjecture.LogBound.TraceCharts.TargetDomain
import SectionConjecture.LogBound.PeriodBoxes.Perturbation

/-!
# The perturbation in the chosen open chart

Trperiod 982–1013 and trmean 316–323. All sufficiently small
displacements stay in one chart of the geometric target. The
neighbourhood works for every function of its coordinate ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence Topology Filter
open Trace TraceRows AV Vertical PeriodBoxes

variable {F k : Type} [Field F] [Field k] [Algebra F ℂ] [Algebra k ℂ]
  {A : AbVar F} {G : AbVar k} {incl : F →+* k}
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {g : ℕ} (o : Origin A g) (W : OriginChart G)

/-- The inverse image of the open chart in Lie coordinates. -/
theorem isOpen_pointAt_chart :
    IsOpen {z : Space g | (schemePt (pointAt hincl a o.lie z)).support ∈ W.emb.opensRange} := by
  let := AGp.ExpTheory.assembled
  let L := o.lie.trans ((AGp.cartAlong (model A) a).d (base_over hincl)).symm
  have hc : Continuous fun z => (schemePt (pointAt hincl a o.lie z)).support := by
    simp only [schemePt_pointAt]
    exact Scheme.pt.continuous_support.comp (AGp.continuous_val.comp
      ((AGp.continuous_exp (AGp.pullAlong (model A) a) (base k ℂ)).comp
        L.toContinuousLinearEquiv.continuous))
  exact W.emb.opensRange.isOpen.preimage hc

/-- It suffices that the geometric origin lies over the rational
origin, as in `target_zero_support`. The underlying cartesian square
need not be given as an arrow of groups. -/
theorem pointOver_zero_mem_chart
    (h₀ : a.hom (schemePt (0 : G.Point k)).support = (0 : (model A).ratPt).val.support) :
    (schemePt (pointOver hincl a 0)).support ∈ W.emb.opensRange := by
  have hz : a.hom (schemePt (pointOver hincl a 0)).support = (0 : (model A).ratPt).val.support := by
    let t := AGp.cartAlong (model A) a
    let e := base_over hincl
    change t.alg.hom ((t.pt e).symm 0).val.support = _
    rw [← Scheme.pt.support_pt, ← t.pt_val e, AddEquiv.apply_symm_apply, AGp.support_zero_pt]
  rw [eq_over_rational a 0 hz h₀]
  exact (W.exists_point_iff (0 : G.Point k)).mp ⟨W.origin, W.point_origin⟩

/-- All sufficiently small displacements land on the geometric chart. -/
theorem eventually_pointAt_κ
    (h₀ : a.hom (schemePt (0 : G.Point k)).support = (0 : (model A).ratPt).val.support) :
    ∀ᶠ δ in 𝓝 (0 : Space g),
      (schemePt (pointAt hincl a o.lie (o.κ δ))).support ∈ W.emb.opensRange := by
  have h : (schemePt (pointAt hincl a o.lie (o.κ 0))).support ∈ W.emb.opensRange := by
    rw [o.center, pointAt, map_zero, map_zero]
    exact pointOver_zero_mem_chart hincl a W h₀
  exact o.analytic_κ.continuousAt.tendsto ((isOpen_pointAt_chart hincl a o W).mem_nhds h)

/-- On one neighbourhood every chart function reads holomorphically
in the displacement coordinates. -/
theorem eventually_analyticAt_chartValue_κ
    (h₀ : a.hom (schemePt (0 : G.Point k)).support = (0 : (model A).ratPt).val.support) :
    ∀ᶠ δ in 𝓝 (0 : Space g), ∀ r : W.R,
      AnalyticAt ℂ (fun y => chartValue W (pointAt hincl a o.lie (o.κ y)) r) δ := by
  filter_upwards [eventually_pointAt_κ hincl a o W h₀, o.analytic_κ.eventually_analyticAt]
    with δ hδ hκ r
  exact (analyticAt_chartValue hincl a o.lie W (isOpen_pointAt_chart hincl a o W)
    (fun _ h => h) r (z := o.κ δ) hδ).comp hκ

end SectionConjecture.LogBound.TraceCharts
