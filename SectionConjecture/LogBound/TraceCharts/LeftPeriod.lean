import SectionConjecture.LogBound.TraceCharts.LeftBranch
import SectionConjecture.LogBound.TraceCharts.Displacement

/-!
# A period representative of the ordinary left branch

Trperiod 982–1013 and trmean 316–323. With the embedding fixed,
invert the designated ordinary slots once near zero. Lift the
resulting group point by the ground perturbation chart. The resulting
period representative can be used before prescribing the arc.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV Filter Topology AlgebraicGeometry OAI.NumberTheory.Transcendence
open Vertical Trace TraceRows InverseChart Counterexample.Coordinates Projection.Geometry
open OAI.NumberTheory.Transcendence.Analytic

/-- Lift a holomorphic germ through zero using the inverse of the
chosen ground coordinates. -/
private theorem period_at_zero {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
    (q : PeriodBoxes.Origin A g) {I : Type} [Fintype I]
    (y : (I → ℂ) → (model A).pt (base F ℂ)) (hy : HolAt y 0) (h₀ : y 0 = 0) :
    ∃ l : (I → ℂ) → Space g, l 0 = 0 ∧ AnalyticAt ℂ l 0 ∧
      ∀ᶠ z in 𝓝 0, (model A).exp (base F ℂ) (q.lie (l z)) = y z := by
  have hc : AnalyticAt ℂ (fun z => q.coords (y z)) 0 := by
    refine AnalyticAt.pi (f := fun i z => q.coords (y z) i) fun i => ?_
    have hr : (model A).alg.X.RegAt (y 0).val.support (q.f i) := by
      rw [h₀]
      exact q.regular_zero i
    have he := hr.holAt_eval.comp (f := fun z => (y z).val) (AGp.regAt_pt_iff.mp hy)
    exact he.analyticAt.sub analyticAt_const
  have hn : AnalyticAt ℂ q.κ (q.coords (y 0)) := by
    rw [h₀, q.coords_zero]
    exact q.analytic_κ
  have ht : Tendsto y (𝓝 0) (𝓝 0) := h₀ ▸ hy.continuousAt.tendsto
  exact ⟨fun z => q.κ (q.coords (y z)), by simp [h₀],
    hn.comp (f := fun z => q.coords (y z)) hc, ht.eventually q.ξ_coords⟩

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ] [Algebra k ℂ]
  (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
  (D : Perturbation P) (T : OriginChart (target P))
  {σ : Type} {u : σ → T.R} (ν : Parameters T.origin u)

/-- One local left inverse in the designated slots, with a holomorphic
period representative through zero. -/
theorem exists_left_period :
    ∃ (L : (ν.J → ℂ) → T.R →ₐ[k] ℂ) (l : (ν.J → ℂ) → Space P.a),
      L 0 = T.atZero ℂ ∧ l 0 = 0 ∧ ∀ᶠ z in 𝓝 0,
        (∀ j, L z (u (ν.index j)) = algebraMap k ℂ (T.origin (u (ν.index j))) + z j) ∧
        (∀ r, AnalyticAt ℂ (fun w => L w r) z) ∧ AnalyticAt ℂ l z ∧
        pointAt hincl (targetCart P) D.q.lie (l z) = T.point (L z) := by
  obtain ⟨L, hL, h⟩ := exists_left_branch T ν (z₀ := 0) id analyticAt_id rfl
  let t := (AGp.cartAlong (model P.A) (targetCart P)).pt (base_over hincl)
  let y (z : ν.J → ℂ) := t (points (target P) ℂ (T.point (L z)))
  have he (z) : pointOver hincl (targetCart P) (y z) = T.point (L z) := by
    change (points (target P) ℂ).symm (t.symm (t _)) = _
    exact (points (target P) ℂ).symm_apply_eq.mpr (t.symm_apply_apply _)
  have h₀ : y 0 = 0 := by
    apply t.symm.injective
    apply (points (target P) ℂ).symm.injective
    change pointOver hincl (targetCart P) (y 0) = pointOver hincl (targetCart P) 0
    rw [he, hL, T.point_atZero, Perturbation.pointOver_zero]
  have hy : HolAt y 0 := by
    have ha : HolAt (fun z => Sp.pt (L z).toRingHom) 0 :=
      Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (h.mono fun z hz r => holAt_iff.mpr (hz.2 r)))
    exact AGp.regAt_pt_iff.mpr (((targetCart P).hom.regAt_pt _).comp
      ((T.emb.regAt_pt _).comp ha))
  obtain ⟨l, hl, hl', hv⟩ := period_at_zero D.q y hy h₀
  refine ⟨L, l, hL, hl, ?_⟩
  filter_upwards [h, hl'.eventually_analyticAt, hv] with z hz ha hvz
  exact ⟨hz.1, hz.2, ha, (congrArg (pointOver hincl (targetCart P)) hvz).trans (he z)⟩

/-- Apply the same left inverse to a prescribed holomorphic tuple of increments. -/
theorem exists_left_period_of_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (d : E → ν.J → ℂ) (hd : AnalyticAt ℂ d 0) (h₀ : d 0 = 0) :
    ∃ (L : E → T.R →ₐ[k] ℂ) (l : E → Space P.a),
      L 0 = T.atZero ℂ ∧ l 0 = 0 ∧ ∀ᶠ z in 𝓝 0,
        (∀ j, L z (u (ν.index j)) = algebraMap k ℂ (T.origin (u (ν.index j))) + d z j) ∧
        (∀ r, AnalyticAt ℂ (fun w => L w r) z) ∧ AnalyticAt ℂ l z ∧
        pointAt hincl (targetCart P) D.q.lie (l z) = T.point (L z) := by
  obtain ⟨L, l, hL, hl, h⟩ := exists_left_period hincl D T ν
  refine ⟨L ∘ d, l ∘ d, by rw [Function.comp_apply, h₀, hL],
    by rw [Function.comp_apply, h₀, hl], ?_⟩
  have ht : Tendsto d (𝓝 0) (𝓝 0) := h₀ ▸ hd.continuousAt.tendsto
  filter_upwards [ht.eventually h, hd.eventually_analyticAt] with z hz hdz
  exact ⟨hz.1, fun x => (hz.2.1 x).comp hdz, hz.2.2.1.comp hdz, hz.2.2.2⟩

end SectionConjecture.LogBound.TraceCharts
