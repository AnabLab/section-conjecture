import SectionConjecture.LogBound.TorusExpansion.ArcAnalyticLift
import SectionConjecture.LogBound.AbelianPanel.BoundaryRow
import SectionConjecture.LogBound.TorusExpansion.ArcSeriesDerivative
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The increment of a marked abelian panel along the actual affine lift

No additional choice of logarithm or of a sheet is needed. Identities of
the partials are in the original, zero-centred scalar expansion.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.AbelianPanel

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix
open Filter Topology Metric MvPowerSeries OAI.NumberTheory.RankCircuits.EC TorusExpansion

variable {h : ℕ}

private theorem constant_near_of_lines (f : (Fin h → ℂ) → ℂ) (x : Fin h → ℂ)
    (flat : ∀ᶠ w in 𝓝 x, ∀ v, HasDerivAt (fun z : ℂ => f (w + z • v)) 0 0) :
    ∀ᶠ w in 𝓝 x, f w = f x := by
  obtain ⟨r, hr, inner⟩ := Metric.mem_nhds_iff.mp flat
  have df (w) (hw : w ∈ ball x r) : DifferentiableAt ℂ f w := by
    apply AnalyticAt.differentiableAt
    apply PeriodRelations.Adelic.Surface.Supplement.Hartogs.analytic
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy
    exact fun v => (inner hy v).differentiableAt
  have dz : (ball x r).EqOn (fderiv ℂ f) 0 := by
    intro w hw
    apply ContinuousLinearMap.ext
    intro v
    have d : HasDerivAt (fun z : ℂ => w + z • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add w
    exact ((df w hw).hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)).unique (inner hw v)
  filter_upwards [ball_mem_nhds x hr] with w hw
  exact isOpen_ball.is_const_of_fderiv_eq_zero isPreconnected_ball
    (fun y hy => (df y hy).differentiableWithinAt) dz hw (mem_ball_self hr)

variable {D H : Hall} {S : Type} [TopologicalSpace S] [PreconnectedSpace S]
    {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))}
    {a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1)}
    (A : Standard E Z a L) (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (r : Pass D H) {B R : Type} [CommRing B] [CommRing R] [Algebra B R] [Algebra.Etale B R]

include hL in
theorem Standard.arc_plot_deriv (q : Plot D) (j : Fin h) :
    HasDerivAt (fun z => (extendBasis (base H) A.b).equivFun (L (r.lift (q.pt z))) j)
      (q.hit (forms r.ψ (A.F.P.conn (.inl ()) (.inr j)))) 0 := by
  choose w hw using fun i =>
    KaehlerDifferential.map_surjective ℚ H.E H.A (invariant (A.b.coord i) Z)
  have eq := A.F.sound.conn (r.plot q) (.inl ()) (.inr j)
  rw [A.conn_eq hL w hw, boundaryRow_map _ _ (map_zero _),
    A.row, fromBlocks_mul_boundaryRow] at eq
  rw [r.hit, A.conn_eq hL w hw]
  simp only [A.row, Matrix.fromBlocks_apply₁₂, Matrix.of_apply] at eq
  exact eq

include hL in
set_option maxHeartbeats 400000 in
theorem Standard.arc_increment_of_spread
    (x b : Fin h → D.A) (j : Fin h)
    (forms_eq : forms r.ψ (A.F.P.conn (.inl ()) (.inr j)) =
      ∑ i, b i • KaehlerDifferential.D ℚ D.A (x i))
    (U : B →+* MvPowerSeries (Fin h) ℂ) {radius : Fin h → ℝ}
    (conv : ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges radius (U a))
    (F : MvPowerSeries (Fin h) ℂ) (hf : (World.inf (RingEquiv.refl ℂ)).Converges radius F)
    (hz : constantCoeff F = 0)
    (ι : D.A →+* R)
    (coords : ∀ i, ∃ d : B, ι (x i) = algebraMap B R d ∧ ∃ c, U d = C c + MvPowerSeries.X i)
    (deriv : ∀ i, ∃ d : B, ι (b i) = algebraMap B R d ∧ pderiv i F = U d)
    (u : C(S, D.Mark)) (y : S → Fin h → ℂ) (cy : Continuous y)
    (hy : ∀ t, y t ∈ (World.inf (RingEquiv.refl ℂ)).disc radius)
    (q : S → R →+* ℂ) (cq : ∀ a, Continuous fun t => q t a)
    (marks : ∀ t, D.eval (u t) = (q t).comp ι)
    (scalar : ∀ t a, q t (algebraMap B R a) = (World.inf (RingEquiv.refl ℂ)).sum (U a) (y t))
    (o : S) (y₀ : y o = 0) (t : S) :
    (extendBasis (base H) A.b).equivFun (L (r.lift (u t)) - L (r.lift (u o))) j =
      (World.inf (RingEquiv.refl ℂ)).sum F (y t) := by
  let W := World.inf (RingEquiv.refl ℂ)
  let k (m : D.Mark) := (extendBasis (base H) A.b).equivFun (L (r.lift m)) j
  have flat : IsLocallyConstant fun s => k (u s) - W.sum F (y s) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    obtain ⟨g, along, localEval⟩ := through_scalar U conv ι u y cy hy q cq marks scalar s
    let f (w : Fin h → ℂ) := k (g w) - W.sum F w
    have same : ∀ᶠ w in 𝓝 (y s), f w = f (y s) := by
      apply constant_near_of_lines
      filter_upwards [eventually_eventually_nhds.mpr localEval] with w hw
      obtain ⟨hg, small, ev⟩ := hw.self_of_nhds
      intro v
      let p := hg.slice v
      have line : HasDerivAt (fun z : ℂ => w + z • v) v 0 := by
        simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add w
      have speed (i : Fin h) : p.hit (KaehlerDifferential.D ℚ D.A (x i)) = v i := by
        obtain ⟨d, hd, c, hc⟩ := coords i
        apply (p.der (x i)).unique
        refine ((hasDerivAt_pi.mp line i).const_add c).congr_of_eventuallyEq ?_
        have hline : Filter.Tendsto (fun z : ℂ => w + z • v) (𝓝 0) (𝓝 w) := by
          simpa using line.continuousAt.tendsto
        have near := hline.eventually hw
        filter_upwards [near] with z hel
        change D.eval (g (w + z • v)) (x i) = _
        rw [hel.2.2 _ _ hd, hc, (W.converges_C radius _).sum_add
          (W.converges_X radius _) hel.2.1, W.sum_C, W.sum_X]
      have ha := hf.analytic.analyticAt small
      have dF := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
      have dk := A.arc_plot_deriv hL r p j
      refine (dk.sub dF).congr_deriv (sub_eq_zero.mpr ?_)
      rw [forms_eq, map_sum, series_derivative ha.hasSeriesAt]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨d, hd, he⟩ := deriv i
      have dc : W.Converges radius (pderiv i F) := he.symm ▸ conv d
      rw [LinearMap.map_smulₛₗ, smul_eq_mul, speed, pderiv_seriesAt_sum i hf dc small,
        (dc.analytic.analyticAt small).constantCoeff_seriesAt, he,
        show p.pt 0 = g w from hg.slice_zero _, ev _ _ hd, mul_comm]
    filter_upwards [along, cy.continuousAt.tendsto.eventually same] with s' h' he
    simpa only [f, h', along.self_of_nhds] using he
  have endEq := flat.apply_eq_of_preconnectedSpace t o
  rw [y₀, W.sum_apply_zero, hz, sub_zero] at endEq
  rw [map_sub, Pi.sub_apply]
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp endEq)

end SectionConjecture.LogBound.AbelianPanel
