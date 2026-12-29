import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.IsolatedZeros
import OAI.Analysis.CircleDomains.Sobolev.HolomorphicInjOnDerivative

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Set Filter Topology

/-- An analytic germ, injective near `0` and vanishing there, has an analytic
inverse germ with nonzero derivative. -/
private lemma inverse_germ {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (F₀ : F 0 = 0)
    {W : Set ℂ} (hW : W ∈ 𝓝 (0 : ℂ)) (hi : InjOn F W) :
    ∃ u : ℂ → ℂ, u 0 = 0 ∧ AnalyticAt ℂ u 0 ∧ deriv u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), F (u z) = z := by
  obtain ⟨O, hOW, oO, hO⟩ := _root_.mem_nhds_iff.mp (inter_mem hW hF.eventually_analyticAt)
  have dO : DifferentiableOn ℂ F O := fun z hz => (hOW hz).2.differentiableAt.differentiableWithinAt
  have iO : InjOn F O := hi.mono fun z hz => (hOW hz).1
  set u := Function.invFunOn F O
  have img : F '' O ∈ 𝓝 (0 : ℂ) := by
    rw [← F₀, ← OAI.CircleDomainRigidity.holomorphicInjOn_map_nhds oO dO iO hO]
    exact image_mem_map (oO.mem_nhds hO)
  have right : ∀ᶠ z in 𝓝 (0 : ℂ), F (u z) = z := by
    filter_upwards [img] with z ⟨w, hw, hz⟩
    exact Function.invFunOn_eq ⟨w, hw, hz⟩
  have ua : AnalyticAt ℂ u 0 := by
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    filter_upwards [img] with z ⟨w, hw, hz⟩
    exact hz ▸ OAI.CircleDomainRigidity.holomorphicInjOn_inverse_differentiableAt oO dO iO hw
  have u₀ : u 0 = 0 := by
    have := iO.leftInvOn_invFunOn hO
    rwa [F₀] at this
  refine ⟨u, u₀, ua, fun h => ?_, right⟩
  have hc : HasDerivAt (F ∘ u) (deriv F (u 0) * deriv u 0) 0 :=
    (u₀ ▸ hF.differentiableAt.hasDerivAt).comp 0 ua.differentiableAt.hasDerivAt
  have hid : HasDerivAt (F ∘ u) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq right
  rw [h, mul_zero] at hc
  exact zero_ne_one (hc.unique hid)

/-- A germ through `0` lying on the coordinate cross and injective near `0`
lies on one axis and is the inverse of an analytic coordinate there. -/
private lemma axis_germ {f : ℂ → ℂ × ℂ} {U : Set ℂ} (hf : AnalyticAt ℂ f 0) (f₀ : f 0 = 0)
    (hu : U ∈ 𝓝 (0 : ℂ)) (fi : InjOn f U)
    (fz : ∀ᶠ z in 𝓝 (0 : ℂ), (f z).1 * (f z).2 = 0) :
    ∃ u : ℂ → ℂ, u 0 = 0 ∧ AnalyticAt ℂ u 0 ∧ deriv u 0 ≠ 0 ∧
      ((∀ᶠ z in 𝓝 (0 : ℂ), f (u z) = (z, 0)) ∨ ∀ᶠ z in 𝓝 (0 : ℂ), f (u z) = (0, z)) := by
  have h₁ : AnalyticAt ℂ (fun z => (f z).1) 0 := analyticAt_fst.comp hf
  have h₂ : AnalyticAt ℂ (fun z => (f z).2) 0 := analyticAt_snd.comp hf
  have zero : (∀ᶠ z in 𝓝 (0 : ℂ), (f z).2 = 0) ∨ ∀ᶠ z in 𝓝 (0 : ℂ), (f z).1 = 0 := by
    rcases h₂.eventually_eq_zero_or_eventually_ne_zero with h | h₂'
    · exact .inl h
    rcases h₁.eventually_eq_zero_or_eventually_ne_zero with h | h₁'
    · exact .inr h
    obtain ⟨z, hz, h1, h2⟩ := ((fz.filter_mono nhdsWithin_le_nhds).and (h₁'.and h₂')).exists
    exact absurd hz (mul_ne_zero h1 h2)
  rcases zero with hz | hz
  · obtain ⟨u, u₀, ua, ud, hr⟩ := inverse_germ h₁ (by simp [f₀]) (inter_mem hu hz)
      fun x hx y hy hxy => fi hx.1 hy.1 (Prod.ext hxy (hx.2.trans hy.2.symm))
    refine ⟨u, u₀, ua, ud, .inl ?_⟩
    have ht := ua.continuousAt.tendsto
    rw [u₀] at ht
    filter_upwards [hr, ht.eventually hz] with z h1 h2 using Prod.ext h1 h2
  · obtain ⟨u, u₀, ua, ud, hr⟩ := inverse_germ h₂ (by simp [f₀]) (inter_mem hu hz)
      fun x hx y hy hxy => fi hx.1 hy.1 (Prod.ext (hx.2.trans hy.2.symm) hxy)
    refine ⟨u, u₀, ua, ud, .inr ?_⟩
    have ht := ua.continuousAt.tendsto
    rw [u₀] at ht
    filter_upwards [hr, ht.eventually hz] with z h1 h2 using Prod.ext h2 h1

/-- Choose the order of the two axes so that the first normalized
branch is the lower one. The inverse parameters retain their derivatives. -/
theorem node_axes {f g : ℂ → ℂ × ℂ} {U : Set ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (f₀ : f 0 = 0) (g₀ : g 0 = 0)
    (hu : U ∈ 𝓝 (0 : ℂ)) (fi : InjOn f U) (gi : InjOn g U)
    (sep : ∀ x ∈ U, ∀ y ∈ U, f x = g y → x = 0)
    (fz : ∀ᶠ z in 𝓝 (0 : ℂ), (f z).1 * (f z).2 = 0)
    (gz : ∀ᶠ z in 𝓝 (0 : ℂ), (g z).1 * (g z).2 = 0) :
    ∃ (swap : Bool) (u v : ℂ → ℂ), u 0 = 0 ∧ v 0 = 0 ∧
      AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ deriv u 0 ≠ 0 ∧ deriv v 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        f (u z) = (bif swap then (0, z) else (z, 0)) ∧
        g (v z) = (bif swap then (z, 0) else (0, z)) := by
  obtain ⟨u, u₀, ua, ud, hf'⟩ := axis_germ hf f₀ hu fi fz
  obtain ⟨v, v₀, va, vd, hg'⟩ := axis_germ hg g₀ hu gi gz
  have inU {w : ℂ → ℂ} (ha : AnalyticAt ℂ w 0) (h₀ : w 0 = 0) : ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ U := by
    have ht := ha.continuousAt.tendsto
    rw [h₀] at ht
    exact ht.eventually hu
  have clash (φ : ℂ → ℂ × ℂ) (hφ : ∀ z, φ z = 0 → z = 0)
      (hF : ∀ᶠ z in 𝓝 (0 : ℂ), f (u z) = φ z) (hG : ∀ᶠ z in 𝓝 (0 : ℂ), g (v z) = φ z) :
      False := by
    obtain ⟨z, hz, ⟨h1, h2⟩, h3, h4⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
      (((hF.and hG).and ((inU ua u₀).and (inU va v₀))).filter_mono nhdsWithin_le_nhds)).exists
    have h0 : u z = 0 := sep _ h3 _ h4 (h1.trans h2.symm)
    exact hz (hφ z (h1.symm.trans (h0 ▸ f₀)))
  rcases hf' with hf' | hf' <;> rcases hg' with hg' | hg'
  · exact (clash (fun z => (z, 0)) (fun z h => congrArg Prod.fst h) hf' hg').elim
  · exact ⟨false, u, v, u₀, v₀, ua, va, ud, vd, hf'.and hg'⟩
  · exact ⟨true, u, v, u₀, v₀, ua, va, ud, vd, hf'.and hg'⟩
  · exact (clash (fun z => (0, z)) (fun z h => congrArg Prod.snd h) hf' hg').elim

end SectionConjecture.LogBound.PlaneAnchor.Node
