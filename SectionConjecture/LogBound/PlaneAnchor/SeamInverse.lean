import SectionConjecture.LogBound.PlaneAnchor.BranchAxis
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions

/-! # Product coordinates at the boundary of a node box -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {C : Chart S G} {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {g : G}

/-- Near the node, keep the first axis divided by the chosen seam value
and use the original equation as second coordinate. The neighbourhood is
independent of that value. Apply the same result to `hc.swap` at the other seam. -/
theorem At.seam_inverse (hc : C.At F p a g) :
    ∀ᶠ z in 𝓝 ((p, g, (0 : ℂ)), a p), (C.uv z).1 ≠ 0 → ∀ u : ℂ, u ≠ 0 →
      let dir := fun t => (C.uv t).1 / u
      let L := fun t => (dir t, F.equation t)
      AnalyticAt ℂ dir z ∧
      ∃ q : (S × G × ℂ) × ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ q (z.1, L z) ∧
        (∀ᶠ t in 𝓝 z, q (t.1, L t) = t.2) ∧
        ∀ᶠ v in 𝓝 (z.1, L z), L (v.1, q v) = v.2 := by
  have ht : Tendsto (fun t => (t.1, C.uv t)) (𝓝 ((p, g, (0 : ℂ)), a p))
      (𝓝 ((p, g, 0), (0 : ℂ × ℂ))) := by
    rw [← hc.origins.self_of_nhds]
    exact continuousAt_fst.tendsto.prodMk_nhds hc.forward.continuousAt.tendsto
  have he : ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), a p),
      F.equation t = (C.uv t).1 * (C.uv t).2 - t.1.2.2 * C.h t.1 := by
    filter_upwards [hc.left, ht.eventually hc.equation] with t hl h
    change F.equation (t.1, C.xy (t.1, C.uv t)) =
      (C.uv t).1 * (C.uv t).2 - t.1.2.2 * C.h t.1 at h
    rw [hl] at h
    exact h
  filter_upwards [hc.forward.eventually_analyticAt, hc.left.eventually_nhds,
    he.eventually_nhds, (continuous_fst.tendsto ((p, g, (0 : ℂ)), a p)).eventually
      hc.unit.eventually_analyticAt, ht.eventually hc.inverse.eventually_analyticAt,
    ht.eventually hc.right.eventually_nhds, ht.eventually hc.equation.eventually_nhds]
    with z hf hl hz hh hi hr hq
  intro hn u hu dir L
  let w := (z.1, L z)
  let d (v : (S × G × ℂ) × ℂ × ℂ) := u * v.2.1
  let W (v : (S × G × ℂ) × ℂ × ℂ) :=
    (v.1, d v, (v.2.2 + v.1.2.2 * C.h v.1) / d v)
  have hdn : d w ≠ 0 := by
    change u * ((C.uv z).1 / u) ≠ 0
    rwa [mul_div_cancel₀ _ hu]
  have hd : AnalyticAt ℂ d w := analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)
  have hW : AnalyticAt ℂ W w := by
    have htime : AnalyticAt ℂ (fun v => v.1.2.2) w :=
      analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
    have hval : AnalyticAt ℂ (fun v => v.2.2) w := analyticAt_snd.comp analyticAt_snd
    have hunit : AnalyticAt ℂ (fun v => C.h v.1) w := hh.comp_of_eq analyticAt_fst rfl
    exact analyticAt_fst.prod (hd.prod ((hval.add (htime.mul hunit)).div hd hdn))
  have recover : ∀ᶠ t in 𝓝 z, W (t.1, L t) = (t.1, C.uv t) := by
    filter_upwards [hz, hf.continuousAt.fst.eventually_ne hn] with t hF hne
    change (C.uv t).1 ≠ 0 at hne
    simp only [W, d, L, dir, mul_div_cancel₀ _ hu, hF, sub_add_cancel,
      mul_div_cancel_left₀ _ hne, Prod.mk.eta]
  refine ⟨(analyticAt_fst.comp hf).div_const, C.xy ∘ W,
    hi.comp_of_eq hW recover.self_of_nhds, ?_, ?_⟩
  · filter_upwards [hl, recover] with t hleft hw
    rw [Function.comp_apply, hw]
    exact hleft
  · have hw : Tendsto W (𝓝 w) (𝓝 (z.1, C.uv z)) := by
      rw [← recover.self_of_nhds]
      exact hW.continuousAt.tendsto
    filter_upwards [hd.continuousAt.eventually_ne hdn, hw.eventually hr, hw.eventually hq]
      with v hv hright heq
    apply Prod.ext
    · change (C.uv ((W v).1, C.xy (W v))).1 / u = v.2.1
      rw [hright]
      exact mul_div_cancel_left₀ _ hu
    · change F.equation ((W v).1, C.xy (W v)) = v.2.2
      rw [heq]
      change d v * ((v.2.2 + v.1.2.2 * C.h v.1) / d v) - v.1.2.2 * C.h v.1 = v.2.2
      rw [mul_div_cancel₀ _ hv, add_sub_cancel_right]

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
