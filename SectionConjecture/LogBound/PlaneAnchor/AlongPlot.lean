import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import SectionConjecture.LogBound.PlaneAnchor.AlongHit

/-!
# Varying the base in the located strips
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
    (P : PlaneChart S z F) {B : Hall} (b : Hom B S.H) (G : τ → B.A)

variable {P b G} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 P.star.U.H n}

/-- Over a tangential plot, any two lifts give the same connection
matrix. The actual starting marks need not be equal. -/
theorem Along.same_hit {g : Plot B} {r : ℂ} {p q : Plot P.star.U.H}
    (hp : P.Along b G g r p) (hq : P.Along b G g r q)
    (expansion : P.TangentExpansion b G) (ω : Ω[P.star.U.H.A⁄ℚ]) :
    p.hit ω = q.hit ω := by
  have he : P.star.U.H.loc (p.pt 0) = P.star.U.H.loc (q.pt 0) :=
    P.coords_inj (hp.self_of_nhds.trans hq.self_of_nhds.symm)
  obtain ⟨m, a, η, h⟩ := expansion ω
  rw [h g r p hp, h g r q hq]
  simp only [Hall.eval, he]

/-- Keep the base plot and use fixed time on each parallel slice.
Both the marked motion and the matrix on the smooth connection are
retained, for the analytic limit and its algebraic descent respectively. -/
theorem Located.parallel (g : Plot B)
    {T : MarkedStrip V (B.loc (g.pt 0), (0 : ℂ)) Prod.snd}
    (located : P.Located T.mark (b.pt ∘ Prod.fst)
      (fun x j => x.1 (G j)) (B.loc (g.pt 0), 0) Prod.snd)
    (analytic : P.ChartAnalytic) (lift : MarkedStrip.PlotLaw P.star.U.H)
    (expansion : P.TangentExpansion b G) :
    ∃ M : ℂ → Matrix n n ℂ,
      T.Sweeps (fun q => (B.loc (g.pt q.1), q.2)) 0 M ∧
      ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ p, P.Along b G g r p ∧ V.conn.map p.hit = M r := by
  let y (r t : ℂ) := (B.loc (g.pt t), r)
  let Good (r : ℂ) (M : Matrix n n ℂ) :=
    (∃ τ : ℂ, Nonempty (T.Motion (y r) (fun t => τ + 0 * t) M)) ∧
      (∃ p, P.Along b G g r p ∧ V.conn.map p.hit = M)
  have hy : Tendsto (fun r => y r 0) (𝓝[≠] (0 : ℂ)) (𝓝 (B.loc (g.pt 0), (0 : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hcy : ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt (fun t => B.loc (g.pt t)) t := by
    filter_upwards [g.glass.eventually] with t ht
    exact B.loc.continuous.continuousAt.comp ht.cont
  have exists_good : ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ M, Good r M := by
    unfold Located at located
    filter_upwards [hy.eventually (eventually_eventually_nhds.mpr located),
      self_mem_nhdsWithin] with r h hr
    let d := Complex.log r / (2 * Real.pi * Complex.I)
    have hd : Puiseux.q d = r := by
      have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      rw [Puiseux.q, mul_div_cancel₀ _ hc, Complex.exp_log hr]
    let u (t : ℂ) := P.star.U.H.loc (T.mark (y r t) d)
    have coords : ∀ᶠ t in 𝓝 (0 : ℂ), P.coords (u t) =
        eval₂Hom ((B.eval (g.pt t)).comp b.ψ) (splice (fun j => B.eval (g.pt t) (G j)) r) := by
      have cy : ContinuousAt (y r) 0 := hcy.self_of_nhds.prodMk_nhds continuousAt_const
      filter_upwards [cy.eventually h] with t ht
      exact ht d hd
    obtain ⟨ha, hu⟩ := analytic u (fun t => b.pt (B.loc (g.pt t)))
      (fun t j => B.eval (g.pt t) (G j)) (fun _ => r) (fun a => g.hol (b.ψ a))
      (fun j => g.hol (G j)) analyticAt_const (by
        filter_upwards [hcy] with t ht
        exact ⟨b.pt.continuous.continuousAt.comp ht,
          continuousAt_pi.mpr fun j => (Sol.continuous_apply (G j)).continuousAt.comp ht,
          continuousAt_const⟩) coords
    obtain ⟨p, -, hp⟩ := lift u (T.mark (y r 0) d) rfl hu ha
    have along (p : Plot P.star.U.H) (hp : ∀ᶠ t in 𝓝 (0 : ℂ), P.star.U.H.loc (p.pt t) = u t) :
        P.Along b G g r p := by
      unfold Along
      filter_upwards [hp, coords] with t ht he
      rw [ht, he]
    have AP := along p (hp.mono fun _ h => h.1)
    refine ⟨V.conn.map p.hit, ⟨d, ?_⟩, p, AP, rfl⟩
    simp only [zero_mul, add_zero]
    refine ⟨⟨u, ha, hu, ?_, fun q hq => ?_⟩⟩
    · filter_upwards [hcy] with t ht
      exact ⟨ht.prodMk_nhds continuousAt_const, continuousAt_const, hd, rfl⟩
    · exact Matrix.ext fun i j => (along q hq).same_hit AP expansion (V.conn i j)
  choose! M hM using fun r (h : ∃ M, Good r M) => h
  refine ⟨M, ⟨hy, ?_⟩, ?_⟩
  · exact exists_good.mono fun r h => (hM r h).1
  · exact exists_good.mono fun r h => (hM r h).2

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
