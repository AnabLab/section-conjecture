import SectionConjecture.LogBound.TraceCharts.EndpointBase
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic

/-!
# Continuing the marked series to a sample

Trmark, the window on the cover. The convergence radius of the Taylor
lift of a room can depend on the room. Use this lift on an initial
segment, and continue just the marked function along the ray. Its
outer corner comes from the price on the marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.EndpointBase

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux MarkedCharts Polynomial Metric Filter Set
open scoped Topology

/-- A coincidence on a short punctured disk propagates to the end of
the ray. Analyticity is only required near the positive real segment. -/
private theorem propagate (a b : ℂ → ℂ)
    (ha : ∀ τ : ℂ, ‖τ‖ ≤ 1 → τ ≠ 0 → AnalyticAt ℂ a τ)
    (hb : ∀ τ : ℂ, ‖τ‖ ≤ 1 → τ ≠ 0 → AnalyticAt ℂ b τ)
    (h : ∀ᶠ τ in 𝓝 (0 : ℂ), τ ≠ 0 → a τ = b τ) :
    a 1 = b 1 := by
  let I := Complex.ofReal '' Ioc (0 : ℝ) 1
  have hi : IsPreconnected I := isPreconnected_Ioc.image _ Complex.continuous_ofReal.continuousOn
  have hm (τ : ℂ) (hτ : τ ∈ I) : ‖τ‖ ≤ 1 ∧ τ ≠ 0 := by
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hτ
    exact ⟨by simpa [abs_of_pos ht] using ht', by exact_mod_cast ht.ne'⟩
  have h₁ : (1 : ℂ) ∈ I := ⟨1, ⟨zero_lt_one, le_rfl⟩, Complex.ofReal_one⟩
  have hA : AnalyticOnNhd ℂ a I := fun τ hτ => ha τ (hm τ hτ).1 (hm τ hτ).2
  have hB : AnalyticOnNhd ℂ b I := fun τ hτ => hb τ (hm τ hτ).1 (hm τ hτ).2
  obtain ⟨ε, he, heq⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min he zero_lt_one)
  have htI : (t : ℂ) ∈ I := ⟨t, ⟨ht, (lt_min_iff.mp ht').2.le⟩, rfl⟩
  have hε : (t : ℂ) ∈ ball (0 : ℂ) ε := by
    simpa [abs_of_pos ht] using (lt_min_iff.mp ht').1
  refine hA.eqOn_of_preconnected_of_eventuallyEq hB hi htI ?_ h₁
  filter_upwards [isOpen_ball.mem_nhds hε, eventually_ne_nhds (hm _ htI).2] with τ hτ hn
  exact heq hτ hn

/-- The ray can have zero entries in the non-pole variables. -/
private theorem analytic_ray {J : Type} [Fintype J] {σ : qbar →+* ℂ}
    {w c : J → ℂ} {f : Puiseux J qbar}
    (hw : Absolute σ w f) (hc : Absolute σ c f) (hlt : ∀ j, ‖w j‖ < ‖c j‖)
    (τ : ℂ) (hτ : ‖τ‖ ≤ 1) (hn : τ ≠ 0) :
    AnalyticAt ℂ (fun u : ℂ => eval σ (u • w) f) τ := by
  let T := {u : ℂ | u ≠ 0 ∧ ∀ j, ‖(u • w) j‖ < ‖c j‖}
  have ht : T ∈ 𝓝 τ := by
    refine (eventually_ne_nhds hn).and (eventually_all.mpr fun j => ?_)
    have hj : ‖(τ • w) j‖ < ‖c j‖ := by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ).trans_lt (hlt j)
    exact (show Continuous (fun u : ℂ => ‖(u • w) j‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds hj)
  refine DifferentiableOn.analyticAt (fun u hu => ?_) ht
  refine ((hc.holomorphic hu.2 ?_).comp u
    (differentiableAt_id.smul_const w)).differentiableWithinAt
  intro i hi j hj
  exact hw.regular i hi j ((mul_eq_zero.mp hj).resolve_left hu.1)

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U)
  (σ₀ : qbar →+* ℂ) {w : U.Var → ℂ}
  {ι : Type} [Fintype ι] {ρ : ℝ} {a : (ι → ℂ) → S.A →+* ℂ}
  {t : (ι → ℂ) → ℂ} {p₀ : L.r.D →+* ℂ}

/-- Use a lift-dependent radius only near zero and the marked outer
corner at the sample. No radius of a room function enters the choice
of the sample. The priced series can be a restriction that agrees on
the ray. The peg must be nonzero at the sample. -/
theorem eval_vertex_of_germ
    (hsmall : ∃ r > 0, ∀ z : U.Var → ℂ, (∀ i, ‖z i‖ < r) →
      (S.c ∈ S.C.holes → z none ≠ 0) →
      (∀ x, Absolute σ₀ z (RoomEndpoint.series L x)) ∧
      (∀ f, Absolute σ₀ z (L.marking f)))
    (Sh : DiskSheets L.r.E 0 ρ (RoomMarks.baseFamily L.r a t p₀))
    (ha : ∀ f, ContinuousOn (fun y => a y f) (Metric.ball 0 ρ))
    (hshade : ∀ y ∈ Metric.ball 0 ρ, (shade S.C S.c M.e).eval₂ (a y) (t y) ≠ 0)
    {emb : ℂ → ι → ℂ} (hemb : AnalyticOnNhd ℂ emb (Metric.closedBall 0 1))
    (hmaps : Set.MapsTo emb (Metric.closedBall 0 1) (Metric.ball 0 ρ))
    (hau : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ i,
      a (emb τ) (U.u i) = σ₀ (M.q (U.u i)) + τ * w (some i))
    (ht : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, t (emb τ) = τ * w none)
    (hw : S.c ∈ S.C.holes → w none ≠ 0)
    (i : Fin (Module.finrank L.r.D L.r.E))
    (hi : ∀ x, Sh.b i (emb 0) x = σ₀ (MvPowerSeries.constantCoeff (L.δ x)))
    (q₀ : M.F.A →+* ℂ) (f : M.F.A)
    {v c : U.Var → ℂ} {g : Puiseux U.Var qbar}
    (hg : ∀ τ : ℂ, eval σ₀ (τ • v) g = eval σ₀ (τ • w) (L.marking f))
    (hm : Absolute σ₀ v g) (hc : Absolute σ₀ c g) (hlt : ∀ j, ‖v j‖ < ‖c j‖) :
    eval σ₀ v g = RoomMarks.markFamily L.r (Sh.b i) q₀ (emb 1) f := by
  have peg (τ : ℂ) (h : τ ∈ closedBall (0 : ℂ) 1) (hn : τ ≠ 0) :
      Sh.b i (emb τ) L.r.peg ≠ 0 := by
    refine RoomMarks.peg_ne_zero_of_above L.r (ht := hshade _ (hmaps h)) (fun x => ?_)
      (fun hmem => (ht τ h).symm ▸ mul_ne_zero hn (hw hmem))
    rw [Sh.above i (hmaps h) x, RoomMarks.baseFamily_of_ne L.r a t p₀ (hshade _ (hmaps h))]
  let b := fun τ : ℂ => RoomMarks.markFamily L.r (Sh.b i) q₀ (emb τ) f
  have hb (τ : ℂ) (h : ‖τ‖ ≤ 1) (hn : τ ≠ 0) : AnalyticAt ℂ b τ := by
    have ht' : τ ∈ closedBall (0 : ℂ) 1 := by simpa using h
    exact (RoomMarks.analyticAt_markFamily L.r (Sh.b i) q₀
      (fun x => Sh.holo i x _ (hmaps ht')) (peg _ ht' hn) f).comp (hemb τ ht')
  suffices heq : ∀ᶠ τ in 𝓝 (0 : ℂ), τ ≠ 0 → eval σ₀ (τ • v) g = b τ by
    simpa using propagate _ b (analytic_ray hm hc hlt) hb heq
  obtain ⟨r, hr, hs⟩ := hsmall
  have he : ∀ᶠ τ : ℂ in 𝓝 0, ∀ j, ‖(τ • w) j‖ < r :=
    eventually_all.mpr fun j =>
      (show Continuous (fun τ : ℂ => ‖(τ • w) j‖) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using hr))
  filter_upwards [he, closedBall_mem_nhds (0 : ℂ) zero_lt_one] with τ hτ h₁ hn
  obtain ⟨hx, hf⟩ := hs _ hτ (fun hmem => mul_ne_zero hn (hw hmem))
  have hmul : MapsTo (fun u : ℂ => u * τ) (closedBall 0 1) (closedBall 0 1) := by
    intro u hu
    simp only [mem_closedBall, dist_zero_right, norm_mul] at h₁ hu ⊢
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans h₁
  have e := eval_marking_eq_markFamily_of_ray L σ₀ hx Sh ha hshade
    (hemb.continuousOn.comp
      (show Continuous (fun u : ℂ => u * τ) by fun_prop).continuousOn hmul)
    (hmaps.comp hmul)
    (fun u hu j => by rw [Function.comp_apply, hau _ (hmul hu), Pi.smul_apply,
      smul_eq_mul, mul_assoc])
    (fun u hu => by rw [Function.comp_apply, ht _ (hmul hu), Pi.smul_apply,
      smul_eq_mul, mul_assoc]) i (by simpa using hi) q₀ f (hf f)
    (by simpa using peg τ h₁ hn)
  rw [hg]
  simpa [b] using e

/-- Use a lift-dependent radius only near zero and the marked outer
corner at the sample. No radius of a room function enters the choice
of the sample. The peg must be nonzero at the sample. -/
theorem eval_marking_of_germ
    (hsmall : ∃ r > 0, ∀ z : U.Var → ℂ, (∀ i, ‖z i‖ < r) →
      (S.c ∈ S.C.holes → z none ≠ 0) →
      (∀ x, Absolute σ₀ z (RoomEndpoint.series L x)) ∧
      (∀ f, Absolute σ₀ z (L.marking f)))
    (Sh : DiskSheets L.r.E 0 ρ (RoomMarks.baseFamily L.r a t p₀))
    (ha : ∀ f, ContinuousOn (fun y => a y f) (Metric.ball 0 ρ))
    (hshade : ∀ y ∈ Metric.ball 0 ρ, (shade S.C S.c M.e).eval₂ (a y) (t y) ≠ 0)
    {emb : ℂ → ι → ℂ} (hemb : AnalyticOnNhd ℂ emb (Metric.closedBall 0 1))
    (hmaps : Set.MapsTo emb (Metric.closedBall 0 1) (Metric.ball 0 ρ))
    (hau : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ i,
      a (emb τ) (U.u i) = σ₀ (M.q (U.u i)) + τ * w (some i))
    (ht : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, t (emb τ) = τ * w none)
    (hw : S.c ∈ S.C.holes → w none ≠ 0)
    (i : Fin (Module.finrank L.r.D L.r.E))
    (hi : ∀ x, Sh.b i (emb 0) x = σ₀ (MvPowerSeries.constantCoeff (L.δ x)))
    (q₀ : M.F.A →+* ℂ) (f : M.F.A) (hm : Absolute σ₀ w (L.marking f))
    {c : U.Var → ℂ} (hc : Absolute σ₀ c (L.marking f)) (hlt : ∀ j, ‖w j‖ < ‖c j‖) :
    eval σ₀ w (L.marking f) = RoomMarks.markFamily L.r (Sh.b i) q₀ (emb 1) f := by
  exact eval_vertex_of_germ L σ₀ hsmall Sh ha hshade hemb hmaps hau ht hw i hi q₀ f
    (v := w) (g := L.marking f) (fun _ => rfl) hm hc hlt

end

end SectionConjecture.LogBound.TraceCharts.EndpointBase
