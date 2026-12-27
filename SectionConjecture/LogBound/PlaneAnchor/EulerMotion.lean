import SectionConjecture.LogBound.PlaneAnchor.EulerMatrix

/-!
# Exponential plots on the located strip
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial
open Filter Topology
open scoped KaehlerDifferential Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F)

/-- Analyticity and continuity detected by the plane coordinates. -/
def ChartAnalytic : Prop :=
  ∀ (u : ℂ → P.star.U.H.Pt) (b : ℂ → S.H.Pt) (G : ℂ → τ → ℂ) (w : ℂ → ℂ),
    (∀ a : S.A, AnalyticAt ℂ (fun t => b t a) 0) →
    (∀ j, AnalyticAt ℂ (fun t => G t j) 0) → AnalyticAt ℂ w 0 →
    (∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt b t ∧ ContinuousAt G t ∧ ContinuousAt w t) →
    (∀ᶠ t in 𝓝 (0 : ℂ), P.coords (u t) = eval₂Hom (b t).toRingHom (splice (G t) (w t))) →
    (∀ a : P.star.U.H.A, AnalyticAt ℂ (fun t => u t a) 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt u t

variable {P} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 P.star.U.H n}
    {B : Type*} [TopologicalSpace B] {s : B}
    {T : MarkedStrip V (s, (0 : ℂ)) Prod.snd} {b : B → S.H.Pt} {G : B → τ → ℂ}

local notation "c" => (2 * Real.pi * Complex.I : ℂ)

/-- Exponential motion on the original sheet at fixed base and free
coefficients. The initial point for the matrix evaluation is retained. -/
theorem Located.exponential
    (located : P.Located T.mark (b ∘ Prod.fst) (G ∘ Prod.fst) (s, 0) Prod.snd)
    (analytic : P.ChartAnalytic) (W : Matrix n n P.star.U.H.A)
    (hit : ∀ (r : ℂ) (p : Plot P.star.U.H),
      (∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (p.pt t)) =
        eval₂Hom (b s).toRingHom (splice (G s) (r * Complex.exp t))) →
      V.conn.map p.hit = W.map (P.star.U.H.eval (p.pt 0))) :
    ∃ u : ℂ → P.star.U.H.Pt,
      (∀ᶠ r in 𝓝[≠] (0 : ℂ),
        P.coords (u r) = eval₂Hom (b s).toRingHom (splice (G s) r)) ∧
      T.Sweeps (fun p => (s, p.2 * Complex.exp p.1)) c⁻¹ (fun r => W.map (u r).toRingHom) := by
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let y (r t : ℂ) := (s, r * Complex.exp t)
  let z (r t : ℂ) := Complex.log r / c + c⁻¹ * t
  let x (r t : ℂ) := P.star.U.H.loc (T.mark (y r t) (z r t))
  have q (r : ℂ) (hr : r ≠ 0) (t : ℂ) : Puiseux.q (z r t) = (y r t).2 := by
    dsimp only [z, y]
    rw [Puiseux.q_add, Puiseux.q, Puiseux.q, mul_div_cancel₀ _ hc,
      mul_inv_cancel_left₀ hc, Complex.exp_log hr]
  have hy : Tendsto (fun r => y r 0) (𝓝[≠] (0 : ℂ)) (𝓝 (s, (0 : ℂ))) := by
    simpa only [id_eq, y, Complex.exp_zero, mul_one] using
      (tendsto_const_nhds (x := s)).prodMk_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds (s := {(0 : ℂ)}ᶜ)
          (tendsto_id : Tendsto id (𝓝 (0 : ℂ)) (𝓝 0)))
  have coords : ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∀ᶠ t in 𝓝 (0 : ℂ),
      P.coords (x r t) = eval₂Hom (b s).toRingHom (splice (G s) (r * Complex.exp t)) := by
    unfold Located at located
    filter_upwards [hy.eventually (eventually_eventually_nhds.mpr located),
      self_mem_nhdsWithin] with r h hr
    have cy : Continuous (y r) :=
      continuous_const.prodMk (continuous_const.mul Complex.continuous_exp)
    filter_upwards [cy.continuousAt.eventually h] with t ht
    exact ht _ (q r hr t)
  refine ⟨fun r => x r 0, ?_, hy, ?_⟩
  · filter_upwards [coords] with r h
    simpa only [Complex.exp_zero, mul_one] using h.self_of_nhds
  filter_upwards [coords, self_mem_nhdsWithin] with r h hr
  obtain ⟨ha, ht⟩ := analytic (x r) (fun _ => b s) (fun _ => G s)
    (fun t => r * Complex.exp t) (fun _ => analyticAt_const) (fun _ => analyticAt_const)
    (analyticAt_const.mul analyticAt_id.cexp)
    (Eventually.of_forall fun _ => ⟨continuousAt_const, continuousAt_const,
      (continuous_const.mul Complex.continuous_exp).continuousAt⟩) h
  refine ⟨Complex.log r / c, ⟨⟨x r, ha, ht, ?_, ?_⟩⟩⟩
  · exact Eventually.of_forall fun t => ⟨continuousAt_const.prodMk_nhds
      (continuousAt_const.mul Complex.continuous_exp.continuousAt),
      continuousAt_const.add (continuousAt_const.mul continuousAt_id), q r hr t, rfl⟩
  · intro p hp
    rw [hit r p (by filter_upwards [hp, h] with t ht he; rw [ht, he])]
    rw [Hall.eval, hp.self_of_nhds]

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
