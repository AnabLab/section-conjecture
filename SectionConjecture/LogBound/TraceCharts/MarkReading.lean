import SectionConjecture.LogBound.TraceCharts.MarkCorner
import SectionConjecture.LogBound.TraceCharts.ContinuedMarks

/-!
# Marking evaluations in the continued window

The initial sheet comes from the constant coefficients of the original
room lift. Use the window radius of the priced marking at the samples.
The room lift may have a different convergence radius at each level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.EndpointBase

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MarkedCharts Polynomial Metric Filter Set MovingGates
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U)
  (σ₀ : qbar →+* ℂ) {w : U.Var → ℂ}
  {ι : Type} [Fintype ι] {ρ : ℝ} {a : (ι → ℂ) → S.A →+* ℂ}
  {t : (ι → ℂ) → ℂ} {p₀ : L.r.D →+* ℂ}

/-- An ordinary room has peg one. Every marked function is already
a Taylor series on the room before localization. -/
theorem ordinary_series (h : S.c ∉ S.C.holes) (f : M.F.A) :
    ∃ x, L.marking f = RoomEndpoint.series L x := by
  obtain ⟨x, n, hx⟩ := L.r.clear (L.r.take f)
  have hp : L.r.peg = 1 := by simp [Room.peg, notch, h]
  rw [hp, map_one, one_pow, mul_one] at hx
  exact ⟨x, (congrArg L.pass hx).trans (L.pass_algebraMap x)⟩

/-- At ordinary vertices use the larger corner for the marking
and regularity at the zero root for the inner evaluation. -/
theorem vertex_corner {ink : Ink U.Var} {e : U.Var → ℕ+} (hp : Runs ink e none L.marking)
    {r : U.Var → ℝ} (hr : ∀ j, ink.h (Emb.ofCompleted none σ₀) j < r j)
    (hz : ∀ j, ‖w j‖ < rad e r j) (hw : S.c ∈ S.C.holes → w none ≠ 0) :
    ∃ c : U.Var → ℂ, (∀ j, ‖w j‖ < ‖c j‖) ∧
      ∀ f, Absolute σ₀ w (L.marking f) ∧ Absolute σ₀ c (L.marking f) := by
  by_cases hn : w none ≠ 0
  · exact hp.sample_corner σ₀ hr hz hn
  have h : S.c ∉ S.C.holes := fun h => hn (hw h)
  let s := rad e r none / 2
  have hs : 0 < s := half_pos (rad_pos ..)
  let v := Function.update w none (s : ℂ)
  have hv : ‖v none‖ = s := by simp [v, hs.le]
  have hv' (i) : ‖v i‖ < rad e r i := by
    by_cases hi : i = none
    · subst i
      exact hv.trans_lt (half_lt_self (rad_pos ..))
    simpa [v, hi] using hz i
  obtain ⟨c, hc, ha⟩ := hp.sample_corner σ₀ hr hv' (norm_pos_iff.mp (hv.symm ▸ hs))
  have hlt (i) : ‖w i‖ < ‖c i‖ := by
    by_cases hi : i = none
    · subst i
      simpa [not_not.mp hn] using (norm_nonneg (v none)).trans_lt (hc none)
    simpa [v, hi] using hc i
  refine ⟨c, hlt, fun f => ⟨?_, (ha f).2⟩⟩
  have reg (i) (hi : i ∈ (L.marking f).support) (j) (_ : w j = 0) : 0 ≤ i j := by
    obtain ⟨x, hx⟩ := ordinary_series L h f
    rw [hx] at hi
    exact (show 0 ≤ i from by
      by_contra hi'
      exact hi (coeff_sew_of_not_nonneg (L.δ x) hi')) j
  obtain ⟨d, hd, hd'⟩ := (ha f).2.normalSeriesAt hlt reg
  exact ⟨reg, Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => (hd'.self_of_nhds i).2) hd⟩

/-- One continued sheet computes every regular function in the marking. -/
theorem continued_evaluates
    (hsmall : ∃ r > 0, ∀ z : U.Var → ℂ, (∀ i, ‖z i‖ < r) →
      (∀ x, Absolute σ₀ z (RoomEndpoint.series L x)) ∧
      (z none ≠ 0 → ∀ f, Absolute σ₀ z (L.marking f)))
    (Sh : DiskSheets L.r.E 0 ρ (RoomMarks.baseFamily L.r a t p₀))
    (ha : ∀ f, ContinuousOn (fun y => a y f) (Metric.ball 0 ρ))
    (hshade : ∀ y ∈ Metric.ball 0 ρ, (shade S.C S.c M.e).eval₂ (a y) (t y) ≠ 0)
    {emb : ℂ → ι → ℂ} (hemb : AnalyticOnNhd ℂ emb (Metric.closedBall 0 1))
    (hmaps : Set.MapsTo emb (Metric.closedBall 0 1) (Metric.ball 0 ρ))
    (hau : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ i,
      a (emb τ) (U.u i) = σ₀ (M.q (U.u i)) + τ * w (some i))
    (ht : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, t (emb τ) = τ * w none)
    (hw : S.c ∈ S.C.holes → w none ≠ 0)
    (he : emb 0 = 0) (hρ : 0 < ρ)
    (δ : L.r.E →+* ℂ)
    (hδ : ∀ x, δ (algebraMap L.r.D L.r.E x) = RoomMarks.baseFamily L.r a t p₀ 0 x)
    (hc : ∀ x, δ x = σ₀ (MvPowerSeries.constantCoeff (L.δ x)))
    {ink : Ink U.Var} {e : U.Var → ℕ+} (hp : Runs ink e none L.marking)
    {r : U.Var → ℝ} (hr : ∀ j, ink.h (Emb.ofCompleted none σ₀) j < r j)
    (hz : ∀ j, ‖w j‖ < rad e r j) (q₀ : M.F.A →+* ℂ) :
    ∀ f, Absolute σ₀ w (L.marking f) ∧
      RoomMarks.continued L.r (RoomMarks.baseFamily L.r a t p₀) ρ δ q₀ (emb 1) f =
        eval σ₀ w (L.marking f) := by
  obtain ⟨c, hlt, habs⟩ := vertex_corner L σ₀ hp hr hz hw
  have hg : ∃ r > 0, ∀ z : U.Var → ℂ, (∀ i, ‖z i‖ < r) →
      (S.c ∈ S.C.holes → z none ≠ 0) →
      (∀ x, Absolute σ₀ z (RoomEndpoint.series L x)) ∧
      (∀ f, Absolute σ₀ z (L.marking f)) := by
    obtain ⟨r, hr, h⟩ := hsmall
    refine ⟨r, hr, fun z hz hn => ⟨(h z hz).1, fun f => ?_⟩⟩
    by_cases hc : S.c ∈ S.C.holes
    · exact (h z hz).2 (hn hc) f
    obtain ⟨x, hx⟩ := ordinary_series L hc f
    exact hx.symm ▸ (h z hz).1 x
  have hi (x) : Sh.b (Sh.through hρ δ hδ) (emb 0) x =
      σ₀ (MvPowerSeries.constantCoeff (L.δ x)) := by
    rw [he, Sh.b_through, hc]
  intro f
  rw [RoomMarks.continued_eq_sheetMarks L.r Sh hρ δ hδ q₀ (hmaps (by simp))]
  exact ⟨(habs f).1, (eval_marking_of_germ L σ₀ hg Sh ha hshade hemb hmaps
    hau ht hw _ hi q₀ f (habs f).1 (habs f).2 hlt).symm⟩

end

end SectionConjecture.LogBound.TraceCharts.EndpointBase
