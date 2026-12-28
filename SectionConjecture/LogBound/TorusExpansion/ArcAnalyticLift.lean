import SectionConjecture.LogBound.TraceCharts.EtaleLift
import SectionConjecture.LogBound.MarkedCharts.ReturnLift
import SectionConjecture.LogBound.TorusExpansion.RecenterChart
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import OAI.NumberTheory.ShaAV.Analytic.Complex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Extending a continuous marked leg to local holomorphic parameters

Use the given affine lift at each time. The analytic inverse of the
étale spread and the local inverse of the marking cover agree with
the original continuous families near that time.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Filter Topology Metric MvPowerSeries OAI.NumberTheory.RankCircuits.EC

variable {S : Type} [TopologicalSpace S] {A E : Type} [CommRing A] [CommRing E]
    {D : Hall} {h : ℕ}

set_option maxHeartbeats 400000 in
private theorem through_mark (b : (Fin h → ℂ) → A →+* ℂ)
    (ι : D.A →+* A) (u : C(S, D.Mark)) (y : S → Fin h → ℂ) (cy : Continuous y) (s : S)
    (hb : ∀ᶠ w in 𝓝 (y s), ∀ a, AnalyticAt ℂ (fun w => b w a) w)
    (lift_agrees : ∀ᶠ t in 𝓝 s, D.eval (u t) = (b (y t)).comp ι) :
    ∃ g : (Fin h → ℂ) → D.Mark, (∀ᶠ t in 𝓝 s, g (y t) = u t) ∧
      ∀ᶠ w in 𝓝 (y s), Glass g w ∧ D.eval (g w) = (b w).comp ι := by
  classical
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hb
  let V := ball (y s) r
  have center : y s ∈ V := mem_ball_self hr
  haveI : ContractibleSpace V := (convex_ball _ _).contractibleSpace ⟨_, center⟩
  haveI : LocallyPathConnectedSpace V := isOpen_ball.locallyPathConnectedSpace
  have cont (a : A) : Continuous fun w : V => b w.val a :=
    continuous_iff_continuousAt.mpr fun w =>
      (sub w.property a).continuousAt.comp continuous_subtype_val.continuousAt
  obtain ⟨f, ⟨start, proj⟩, -⟩ := MarkedCharts.return_lift D ι (fun w : V => b w.val)
    cont ⟨_, center⟩ (u s) lift_agrees.self_of_nhds
  let g (w) := if hw : w ∈ V then f ⟨w, hw⟩ else u s
  have ge (w : V) : g w.val = f w := dite_eq_left w.property
  have gc : ContinuousOn g V := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show V.domRestrict g = f from funext ge]
    exact f.continuous
  have eval (w) (hw : w ∈ V) : D.eval (g w) = (b w).comp ι :=
    (congrArg D.eval (ge ⟨w, hw⟩)).trans (proj ⟨w, hw⟩)
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨T, op, he, inj⟩ := D.covering.isLocalHomeomorph.isLocallyInjective (u s)
    have cg : ContinuousAt (g ∘ y) s :=
      (gc.continuousAt (isOpen_ball.mem_nhds center)).comp cy.continuousAt
    have good : (g ∘ y) s ∈ T := by
      rw [Function.comp_apply, show g (y s) = u s from (ge ⟨_, center⟩).trans start]
      exact he
    filter_upwards [lift_agrees, cg.eventually_mem (op.mem_nhds good),
      u.continuous.continuousAt.eventually_mem (op.mem_nhds he),
      cy.continuousAt.eventually_mem (isOpen_ball.mem_nhds center)] with t ev hg hu hv
    apply inj hg hu
    exact Sol.ext fun a => RingHom.congr_fun ((eval _ hv).trans ev.symm) a
  · filter_upwards [isOpen_ball.mem_nhds center] with w hw
    refine ⟨⟨gc.continuousAt (isOpen_ball.mem_nhds hw), fun a => ?_⟩, eval w hw⟩
    refine (sub hw (ι a)).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    exact RingHom.congr_fun (eval _ hv).symm a

variable [Algebra E A] [Algebra.Etale E A]

set_option maxHeartbeats 400000 in
theorem through_scalar (U : E →+* MvPowerSeries (Fin h) ℂ) {radius : Fin h → ℝ}
    (conv : ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges radius (U a))
    (ι : D.A →+* A) (u : C(S, D.Mark)) (y : S → Fin h → ℂ) (cy : Continuous y)
    (hy : ∀ t, y t ∈ (World.inf (RingEquiv.refl ℂ)).disc radius)
    (q : S → A →+* ℂ) (cq : ∀ a, Continuous fun t => q t a)
    (marks : ∀ t, D.eval (u t) = (q t).comp ι)
    (scalar : ∀ t a, q t (algebraMap E A a) = (World.inf (RingEquiv.refl ℂ)).sum (U a) (y t))
    (s : S) :
    ∃ g : (Fin h → ℂ) → D.Mark, (∀ᶠ t in 𝓝 s, g (y t) = u t) ∧
      ∀ᶠ w in 𝓝 (y s), Glass g w ∧ w ∈ (World.inf (RingEquiv.refl ℂ)).disc radius ∧
        ∀ a b, ι a = algebraMap E A b →
          D.eval (g w) a = (World.inf (RingEquiv.refl ℂ)).sum (U b) w := by
  classical
  let W := World.inf (RingEquiv.refl ℂ)
  let p (w : Fin h → ℂ) : E →+* ℂ :=
    if hw : w ∈ W.disc radius then constantCoeff.comp (recenterHom conv hw)
    else (q s).comp (algebraMap E A)
  have eval (w) (hw : w ∈ W.disc radius) (a : E) : p w a = W.sum (U a) w := by
    unfold p
    rw [dite_eq_left hw]
    exact ((conv a).analytic.analyticAt hw).constantCoeff_seriesAt
  have op : IsOpen (W.disc radius : Set (Fin h → ℂ)) := by
    change IsOpen {w : Fin h → ℂ | ∀ i, ‖w i‖ < radius i}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const
  have hp : ∀ᶠ w in 𝓝 (y s), ∀ a, AnalyticAt ℂ (fun w => p w a) w := by
    filter_upwards [op.mem_nhds (hy s)] with w hw
    intro a
    exact ((conv a).analytic.analyticAt hw).analyticAt_complex.congr
      ((op.eventually_mem hw).mono fun z hz => (eval z hz a).symm)
  have cover (t : S) (a : E) : q t (algebraMap E A a) = p (y t) a :=
    (scalar t a).trans (eval _ (hy t) a).symm
  obtain ⟨b, _, analytic, unique⟩ := TraceCharts.EtaleLift.exists_lift hp (q s) (cover s)
  have same := unique y q s cy.continuousAt rfl (fun a => (cq a).continuousAt) rfl
    (Eventually.of_forall cover)
  obtain ⟨g, hg, eg⟩ := through_mark b ι u y cy s (analytic.mono fun _ h => h.2)
    (same.mono fun t ht => by rw [marks t, ht])
  refine ⟨g, hg, ?_⟩
  filter_upwards [eg, analytic, op.mem_nhds (hy s)] with w hma ha hw
  refine ⟨hma.1, hw, fun a d eq => ?_⟩
  rw [hma.2, RingHom.comp_apply, eq, ha.1, eval w hw]

end SectionConjecture.LogBound.TorusExpansion
