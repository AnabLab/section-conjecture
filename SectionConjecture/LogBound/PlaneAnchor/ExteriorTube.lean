import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending a product chart from the central fibre

On the exterior of the node charts the second coordinate is a retraction.
Only its germ along the central fibre matters. Shrinking the base retains
the chosen formula, including its values on the marked branches.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Filter Set Topology

variable {X B Z : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Z]
  {p : X → B} {F : X → B × Z} {b : B}

/-- The image of the locus where the base coordinate is correct contains every
nearby slice. Compactness of the second factor follows from the central slice. -/
private theorem eventually_surjOn (hp : IsProperMap p)
    (hF : IsLocalHomeomorphOn F (p ⁻¹' {b}))
    (h₀ : SurjOn F (p ⁻¹' {b}) ({b} ×ˢ univ))
    (hbase : ∀ x ∈ p ⁻¹' {b}, ∀ᶠ y in 𝓝 x, (F y).1 = p y) :
    ∀ᶠ s in 𝓝 b, SurjOn F (p ⁻¹' {s}) ({s} ×ˢ univ) := by
  let : CompactSpace Z := isCompact_univ_iff.mp <| by
    have h : Prod.snd '' (F '' (p ⁻¹' {b})) = (univ : Set Z) :=
      eq_univ_of_forall fun z =>
        ⟨(b, z), h₀ (show (b, z) ∈ {b} ×ˢ univ from ⟨rfl, trivial⟩), rfl⟩
    rw [← h]
    exact ((hp.isCompact_preimage isCompact_singleton).image_of_continuousOn
      hF.continuousOn).image continuous_snd
  let S := {x | (F x).1 = p x}
  have hcover : ∀ᶠ s in 𝓝 b, ∀ y ∈ (Prod.fst : B × Z → B) ⁻¹' {s}, y ∈ F '' S := by
    apply (isClosedMap_fst_of_compactSpace (X := B) (Y := Z)).eventually_nhds_fiber
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h₀ (show y ∈ {b} ×ˢ univ from ⟨hy, trivial⟩)
    change F '' S ∈ 𝓝 (F x)
    rw [← hF.map_nhds_eq hx]
    exact image_mem_map (hbase x hx)
  filter_upwards [hcover] with s hs
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hs y hy.1
  exact ⟨x, (show (F x).1 = p x from hx).symm.trans hy.1, rfl⟩

/-- A product chart along the fibre of a proper map is a product chart on
an entire open tube. The formula for the chart need only respect the base
locally at points of the central fibre. -/
theorem exists_product_tube [T2Space B] [T2Space Z] (hp : IsProperMap p)
    (hF : IsLocalHomeomorphOn F (p ⁻¹' {b}))
    (h₀ : BijOn F (p ⁻¹' {b}) ({b} ×ˢ univ))
    (hbase : ∀ x ∈ p ⁻¹' {b}, ∀ᶠ y in 𝓝 x, (F y).1 = p y) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      (∀ s ∈ U, BijOn F (p ⁻¹' {s}) ({s} ×ˢ univ)) ∧
      ∃ e : ↥(p ⁻¹' U) ≃ₜ (↥U × Z), ∀ x,
        ((e x).1.val, (e x).2) = F x.val ∧ (e x).1.val = p x.val := by
  obtain ⟨V, hV, hinj⟩ := h₀.injOn.exists_mem_nhdsSet
    (hp.isCompact_preimage isCompact_singleton) (fun _ hx => hF.continuousAt hx)
    (fun x hx => by
      obtain ⟨e, he, h⟩ := hF x hx
      exact ⟨e.source, e.open_source.mem_nhds he, h.symm ▸ e.injOn⟩)
  have hgood : ∀ᶠ s in 𝓝 b, ∀ x ∈ p ⁻¹' {s},
      x ∈ V ∧ (F x).1 = p x ∧
      ∃ e : OpenPartialHomeomorph X (B × Z), x ∈ e.source ∧ F = e := by
    apply hp.isClosedMap.eventually_nhds_fiber
    intro x hx
    obtain ⟨e, he, h⟩ := hF x hx
    filter_upwards [mem_nhdsSet_iff_forall.mp hV x hx, hbase x hx,
      e.open_source.eventually_mem he] with y hy hpy hey
    exact ⟨hy, hpy, e, hey, h⟩
  obtain ⟨U, hU, hOpen, hb⟩ := mem_nhds_iff.mp
    (hgood.and (eventually_surjOn hp hF h₀.surjOn hbase))
  have htube (x : X) (hx : p x ∈ U) := (hU hx).1 x rfl
  have hsub : p ⁻¹' U ⊆ V := fun x hx => (htube x hx).1
  have hproj : ∀ x ∈ p ⁻¹' U, (F x).1 = p x := fun x hx => (htube x hx).2.1
  have hloc : IsLocalHomeomorphOn F (p ⁻¹' U) := fun x hx => (htube x hx).2.2
  have hbij : ∀ s ∈ U, BijOn F (p ⁻¹' {s}) ({s} ×ˢ univ) := by
    intro s hs
    refine ⟨fun x hx => ⟨((hU hs).1 x hx).2.1.trans hx, trivial⟩, ?_, (hU hs).2⟩
    exact hinj.mono fun x hx => ((hU hs).1 x hx).1
  refine ⟨U, hOpen, hb, hbij, ?_⟩
  let i : ↥(p ⁻¹' U) → X := Subtype.val
  have hi : IsOpenEmbedding i := (hOpen.preimage hp.continuous).isOpenEmbedding_subtypeVal
  have hFi : IsLocalHomeomorph (F ∘ i) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hloc.comp hi.isLocalHomeomorph.isLocalHomeomorphOn (fun x _ => x.property))
  have hEmb : IsEmbedding (F ∘ i) :=
    (hFi.isOpenEmbedding_of_injective (fun x y h =>
      Subtype.ext (hinj (hsub x.property) (hsub y.property) h))).isEmbedding
  let j : ↥U × Z → B × Z := Prod.map Subtype.val id
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.prodMap .id
  let g : ↥(p ⁻¹' U) → ↥U × Z := fun x =>
    (⟨(F x.val).1, by rw [hproj x.val x.property]; exact x.property⟩, (F x.val).2)
  have hg : IsEmbedding g := by
    apply hj.of_comp_iff.mp
    exact hEmb
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, hx, he⟩ := (hbij y.1.val y.1.property).surjOn
      (show (y.1.val, y.2) ∈ {y.1.val} ×ˢ univ from ⟨rfl, trivial⟩)
    have hxu : p x ∈ U := (show p x = y.1.val from hx).symm ▸ y.1.property
    refine ⟨⟨x, hxu⟩, ?_⟩
    apply hj.injective
    exact he
  exact ⟨hg.toHomeomorphOfSurjective hsurj, fun x => ⟨rfl, hproj x.val x.property⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
