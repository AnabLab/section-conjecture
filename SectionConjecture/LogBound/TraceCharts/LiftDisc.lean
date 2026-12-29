import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Continuing a local lift inside a compact set

A compact part of the pullback of a local homeomorphism along
a disc is a covering over the interior if its boundary stays over
the boundary. Lift the whole open disc from the chosen centre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.EtaleLift

open Filter Topology Set Metric

private theorem covering {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {f : X → ℂ} (hf : Continuous f) (hinj : IsLocallyInjective f)
    {s : Set ℂ} (hs : IsOpen s)
    (hop : ∀ x, f x ∈ s → ∀ W ∈ 𝓝 x, f '' W ∈ 𝓝 (f x)) :
    IsCoveringMapOn f s := by
  have h : IsLocalHomeomorphOn f (f ⁻¹' s) := by
    apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
    intro x hx
    obtain ⟨U, ho, hu, hi⟩ := hinj x
    let V := U ∩ f ⁻¹' s
    have hv : IsOpen V := ho.inter (hs.preimage hf)
    refine ⟨V, hv.mem_nhds ⟨hu, hx⟩, .of_continuous_injective_isOpenMap
      (hf.comp continuous_subtype_val) (fun a b h => Subtype.ext (hi a.property.1 b.property.1 h)) ?_⟩
    intro W hw
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    change (f ∘ Subtype.val) '' W ∈ _
    rw [Set.image_comp]
    exact hop y.val y.property.2 _ ((hv.isOpenMap_subtype_val W hw).mem_nhds ⟨y, hy, rfl⟩)
  refine hf.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun z hz => ?_) h
  apply ((isClosed_singleton.preimage hf).isCompact).finite
  exact (h.mono (preimage_mono (singleton_subset_iff.mpr hz))).isDiscrete_of_image
    (subsingleton_singleton.anti (image_preimage_subset _ _)).isDiscrete

/-- Lift from the centre of the disc provided the restricted set is
compact and relatively open over the interior. -/
theorem lift_disc {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {r : Y → Z} (hr : IsLocalHomeomorph r) {π : Y → ℂ} (hπ : Continuous π)
    {p : ℂ → Z} (hp : Continuous p) (hread : ∀ y z, r y = p z → π y = z)
    {K : Set Y} (hc : IsCompact K) (hk : ∀ y ∈ K, r y = p (π y))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hi : ∀ y ∈ K, ‖π y‖ < ρ → ∀ᶠ w in 𝓝 y, r w = p (π w) → w ∈ K)
    {y₀ : Y} (hy : y₀ ∈ K) (h0 : π y₀ = 0) :
    ∃ b : ℂ → Y, b 0 = y₀ ∧
      ∀ z : ℂ, ‖z‖ < ρ → b z ∈ K ∧ r (b z) = p z ∧ ContinuousAt b z := by
  classical
  let f : K → ℂ := fun y => π y.val
  have hK : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have hinj : IsLocallyInjective f := by
    intro y
    obtain ⟨U, ho, hu, hj⟩ := hr.isLocallyInjective y
    refine ⟨Subtype.val ⁻¹' U, ho.preimage continuous_subtype_val, hu, ?_⟩
    intro a ha b hb hab
    exact Subtype.ext (hj ha hb ((hk _ a.property).trans
      ((congrArg p hab).trans (hk _ b.property).symm)))
  let D := ball (0 : ℂ) ρ
  have cov : IsCoveringMapOn f D := by
    apply covering (hπ.comp continuous_subtype_val) hinj isOpen_ball
    intro y hy W hw
    obtain ⟨U, hu, hU⟩ := (mem_nhds_subtype _ _ _).mp hw
    obtain ⟨e, he, hre⟩ := hr y
    have hz : p (f y) = e y := (hk _ y.property).symm.trans (congrFun hre _)
    have ht : p (f y) ∈ e.target := hz.symm ▸ e.map_source he
    have hg : Tendsto (fun z => e.symm (p z)) (𝓝 (f y)) (𝓝 (y : Y)) := by
      simpa only [Function.comp_def, hz, e.left_inv he] using
        (e.continuousAt_symm ht).tendsto.comp (hp.tendsto (f y))
    have hi' := hi _ y.property (by simpa [D, mem_ball, dist_zero_right, f] using hy)
    have hpt := (hp.tendsto (f y)).eventually
      (show ∀ᶠ w in 𝓝 (p (f y)), w ∈ e.target from e.open_target.mem_nhds ht)
    filter_upwards [hg.eventually hi', hg.eventually hu, hpt] with z hmem hzu hzt
    have heq : r (e.symm (p z)) = p z := by rw [hre, e.right_inv hzt]
    have hval := hread _ _ heq
    have hzK := hmem (by rw [hval, heq])
    exact ⟨⟨_, hzK⟩, hU hzu, hval⟩
  have ho : IsOpen D := isOpen_ball
  have hz : (0 : ℂ) ∈ D := mem_ball_self hρ
  have := (convex_ball (0 : ℂ) ρ).contractibleSpace ⟨0, hz⟩
  have := ho.locallyPathConnectedSpace
  obtain ⟨b, hb, hb'⟩ := (cov.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(D, ℂ)) (a₀ := ⟨0, hz⟩)
    (e₀ := ⟨_, hy⟩) h0 (fun a => a.property)).exists
  let c (z : ℂ) : D := if h : z ∈ D then ⟨z, h⟩ else ⟨0, hz⟩
  refine ⟨fun z => (b (c z)).val, ?_, fun z h => ?_⟩
  · simp [c, hz, hb]
  have hd : z ∈ D := by simpa [D, mem_ball, dist_zero_right]
  have hval : f (b (c z)) = z := (congrFun hb' (c z)).trans (by simp [c, hd])
  have hcont : ContinuousAt c z := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply continuousAt_id.congr
    filter_upwards [ho.mem_nhds hd] with w hw
    simp [c, hw]
  exact ⟨Subtype.property _, (hk _ (Subtype.property _)).trans (congrArg p hval),
    continuous_subtype_val.continuousAt.comp (b.continuous.continuousAt.comp hcont)⟩

end SectionConjecture.LogBound.TraceCharts.EtaleLift
