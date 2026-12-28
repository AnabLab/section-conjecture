import SectionConjecture.LogBound.SeedEstimates.AnalyticPeriods
import SectionConjecture.LogBound.SeedEstimates.RequestLift
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SegmentDerivative

/-!
# The moving period along a disc on the terminal desk

Use the given lift of the disc at each requested pair. The boundary
variation is horizontal on plots, so its period is holomorphic. No section
of the space of returns or analytic dependence of the return labels is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree MatrixAnalytic Filter Topology
open scoped Matrix.Norms.Elementwise

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {D E : Subtype P}
    {z : ℂ}

private theorem back_continuousAt (l : RefinementChain D E)
    (p : ℂ → EmbeddingReturn E.1) (h : ContinuousAt (fun t => (p t).y) z) :
    ContinuousAt (fun t => (l.back (p t)).y) z := by
  induction l with
  | nil => exact h
  | @step D E F i _ ih =>
    let f := Desk.arrow (show D.1 ≤ E.1 from i)
    exact f.lift.continuous.continuousAt.comp (ih p h)

variable [Tangent.Current] {d : Subtype P} {N : Generators d} {B : Tests N}
    {p : ℂ → EmbeddingReturn E.1} {U : Set ℂ}

private theorem PairRequest.analytic_at (q : PairRequest B E)
    (hu : U ∈ 𝓝 z) (hc : ∀ w ∈ U, ContinuousAt (fun t => (p t).y) w)
    (he : ∀ w ∈ U, ∀ a, AnalyticAt ℂ (fun t => E.1.eval (p t).y a) w) :
    AnalyticAt ℂ (fun t => (q.Y.shot (q.mark (p t))).P.val) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hu] with w hw
  let f := q.w.j.comp q.f
  let u := fun t => (q.mark (p t)).y
  have hs : HodgeMetric.Slice q.Y.B.face u w := by
    refine ⟨f.lift.continuous.continuousAt.comp (back_continuousAt q.chain p (hc w hw)), ?_⟩
    intro i
    let a := q.Y.B.face.X i
    refine (he w hw (q.chain.extend (f.ψ a))).congr (Eventually.of_forall fun t => ?_)
    change _ = q.Y.B.D.eval (f.lift (q.chain.back (p t)).y) a
    rw [f.eval_lift, RingHom.comp_apply, q.chain.back_apply]
  exact (hs.unshift (fun y => (q.Y.c.P y).val) _ (q.Y.c.fits hs.plot)).differentiableAt

section
variable {m n : FI} {X : ℂ → PointComparison m} {Y : ℂ → PointComparison n}

private theorem analytic_dual (h : AnalyticAt ℂ (fun t => (X t).P.val) z) :
    AnalyticAt ℂ (fun t => (X t).dual.P.val) z :=
  analyticAt_matrix_iff.mpr fun i j =>
    (analytic_inverse_period (fun t => (X t).P) h).matrix_apply j i

private theorem analytic_tensor (hx : AnalyticAt ℂ (fun t => (X t).P.val) z)
    (hy : AnalyticAt ℂ (fun t => (Y t).P.val) z) :
    AnalyticAt ℂ (fun t => ((X t).tensor (Y t)).P.val) z :=
  analyticAt_matrix_iff.mpr fun i j =>
    (hx.matrix_apply i.1 j.1).mul (hy.matrix_apply i.2 j.2)
end

private theorem analytic_input
    (hu : U ∈ 𝓝 z) (hc : ∀ w ∈ U, ContinuousAt (fun t => (p t).y) w)
    (he : ∀ w ∈ U, ∀ a, AnalyticAt ℂ (fun t => E.1.eval (p t).y a) w)
    (s : Input E.1.A (EmbeddingReturn E.1)) (h : admissible d B.selection E s) :
    AnalyticAt ℂ (fun t => (s.shot (p t)).P.val) z := by
  refine Requests.induct (B := B)
    (fun b (_ : Requests.{0,0} B E b) => AnalyticAt ℂ (fun t => (b.shot (p t)).P.val) z)
    ?_ ?_ ?_ ?_ (Classical.choice h) .nil
  · intro q
    let X := fun t => q.Y.shot (q.mark (p t))
    have hx := q.analytic_at hu hc he
    rw [q.input_eq]
    exact analytic_tensor (X := X) (Y := fun t => (X t).dual) hx
      (analytic_dual (X := X) hx)
  · exact analyticAt_const
  · exact fun a _ ha => analytic_dual (X := fun t => a.shot (p t)) ha
  · exact fun a b _ _ ha hb => analytic_tensor (X := fun t => a.shot (p t))
      (Y := fun t => b.shot (p t)) ha hb

theorem LivePlan.period_analytic (s : LivePlan (admissible d B.selection) E)
    (hu : U ∈ 𝓝 z) (hc : ∀ w ∈ U, ContinuousAt (fun t => (p t).y) w)
    (he : ∀ w ∈ U, ∀ a, AnalyticAt ℂ (fun t => E.1.eval (p t).y a) w) :
    AnalyticAt ℂ (fun t => (s.root.shot (p t)).P.val) z :=
  s.plan.period_analytic p (he z (mem_of_mem_nhds hu))
    (fun a ha => analytic_input (B := B) hu hc he a (s.allowed a ha))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
