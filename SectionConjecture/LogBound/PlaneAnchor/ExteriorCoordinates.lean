import SectionConjecture.LogBound.PlaneAnchor.ExteriorChart
import SectionConjecture.LogBound.PlaneAnchor.ExteriorRetraction
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Product coordinates up to the seams

The parameter and the retraction form local coordinates. Restrict
to the prescribed labels only after applying the inverse function
theorem. This permits closed collars, with no differentiability
assumption on their boundary.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Set Filter Topology

variable {X B F L : Type} [TopologicalSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : X → B} {label : X → L} {A : Charts B F p label}
  {e : OpenPartialHomeomorph X (B × F)} {x : X} {r : X → X}

/-- Recover both coordinates in one ambient chart. -/
theorem Regular.coordinates [CompleteSpace B] [CompleteSpace F] (hr : Regular A r)
    (he : e ∈ A.atlas) (hx : x ∈ e.source) (h : p x = 0)
    (h₀ : ∀ᶠ y in 𝓝 x, p (r y) = 0) :
    ∃ g : OpenPartialHomeomorph X (B × F), x ∈ g.source ∧
      ∀ᶠ y in 𝓝 x, p y = (g y).1 ∧ r y ∈ e.source ∧
        e (r y) = (0, (g y).2) ∧ label (r y) = label y := by
  let f : B × F → B × F := fun u => (u.1, (e (r (e.symm u))).2)
  let z := (e x).2
  have hxe : e x = (0, z) := Prod.ext ((A.base e he x hx).trans h) rfl
  have hd : ContDiffAt ℝ 1 f (0, z) := by
    rw [← hxe]
    exact contDiffAt_fst.prodMk (hr.smooth e he x hx h).snd
  have hfix : ∀ᶠ y in 𝓝 z, f (0, y) = (0, y) := by
    have ht : Tendsto (fun y : F => ((0 : B), y)) (𝓝 z) (𝓝 (e x)) := by
      rw [hxe]
      exact tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (e.open_target.eventually_mem (e.map_source hx))] with y hy
    have hb := (A.base e he _ (e.map_target hy)).symm
    rw [e.right_inv hy] at hb
    change p (e.symm (0, y)) = 0 at hb
    simp only [f, hr.fixed _ hb, e.right_inv hy]
  obtain ⟨c, hc, hcf⟩ := local_chart (hd.hasStrictFDerivAt one_ne_zero) hfix
    (Eventually.of_forall fun _ => rfl)
  have ht : Tendsto r (𝓝 x) (𝓝 x) := by
    simpa only [hr.fixed x h] using (hr.continuous x h).tendsto
  refine ⟨e.trans c, ⟨hx, show e x ∈ c.source from hxe.symm ▸ hc⟩, ?_⟩
  filter_upwards [e.open_source.eventually_mem hx, ht.eventually (e.open_source.eventually_mem hx),
    h₀, hr.marked x h] with y hy hye hy₀ hm
  have hc' : (e.trans c) y = ((e y).1, (e (r y)).2) := by
    change c (e y) = _
    rw [hcf]
    simp only [f, e.left_inv hy]
  rw [hc']
  exact ⟨(A.base e he _ hy).symm, hye, Prod.ext ((A.base e he _ hye).trans hy₀) rfl, hm⟩

/-- The central part of a subset of the total space. -/
def fibre (p : X → B) (O : Set X) : Set X := {x | x ∈ O ∧ p x = 0}

variable {O : Set X} {g : OpenPartialHomeomorph X (B × F)} {U : Set X}
  {f : O → B × ↥(fibre p O)}

omit [NormedSpace ℝ B] [NormedSpace ℝ F] in
private theorem restrict_embedding
    (he : ∀ z ∈ e.source, (e z).1 = p z)
    (hoU : IsOpen U) (hu : U ⊆ g.source)
    (hr : ∀ y ∈ U, r y ∈ e.source ∧ e (r y) = (0, (g y).2) ∧ (r y ∈ O ↔ y ∈ O))
    (hf : ∀ y : O, y.val ∈ U → (f y).1 = (g y.val).1 ∧ (f y).2.val = r y.val) :
    IsOpenEmbedding ((Subtype.val ⁻¹' U : Set O).domRestrict f) := by
  let S := (Subtype.val ⁻¹' U : Set O)
  let i : S → X := fun y => y.val.val
  have hi : Continuous i := continuous_subtype_val.comp continuous_subtype_val
  have hg : Continuous (g ∘ i) := g.continuousOn.comp_continuous hi (fun y => hu y.property)
  have hk (y : S) : (0, (g (i y)).2) ∈ e.target :=
    (hr _ y.property).2.1 ▸ e.map_source (hr _ y.property).1
  have hread (y : S) : g (i y) = ((f y.val).1, (e (f y.val).2.val).2) := by
    rw [(hf _ y.property).1, (hf _ y.property).2, (hr _ y.property).2.1]
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · refine Continuous.prodMk ?_ ?_
    · exact hg.fst.congr fun y => (hf _ y.property).1.symm
    · apply IsInducing.subtypeVal.continuous_iff.mpr
      refine (e.continuousOn_symm.comp_continuous (continuous_const.prodMk hg.snd) hk).congr ?_
      intro y
      change e.symm (0, (g (i y)).2) = (f y.val).2.val
      rw [(hf _ y.property).2, ← (hr _ y.property).2.1, e.left_inv (hr _ y.property).1]
  · intro y z hyz
    change f y.val = f z.val at hyz
    apply Subtype.ext
    apply Subtype.ext
    exact g.injOn (hu y.property) (hu z.property) (by rw [hread y, hread z, hyz])
  intro V hV
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨Y, hY, rfl⟩ := isOpen_induced_iff.mp hW
  let j : B × ↥(fibre p O) → X := fun z => z.2.val
  let k : B × ↥(fibre p O) → B × F := fun z => (z.1, (e (j z)).2)
  have hj : Continuous j := continuous_subtype_val.comp continuous_snd
  have hk' : ContinuousOn k (j ⁻¹' e.source) :=
    continuousOn_fst.prodMk (e.continuousOn.comp hj.continuousOn (mapsTo_preimage ..)).snd
  have ho := hk'.isOpen_inter_preimage (e.open_source.preimage hj)
    (g.isOpen_image_of_subset_source (hoU.inter hY) (inter_subset_left.trans hu))
  convert ho using 1
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (f y.val).2.val ∈ e.source ∧ k (f y.val) ∈ g '' (U ∩ Y)
    exact ⟨(hf _ y.property).2.symm ▸ (hr _ y.property).1,
      i y, ⟨y.property, hy⟩, hread y⟩
  · rintro ⟨hz, y, ⟨hy, hy'⟩, hzy⟩
    change g y = (z.1, (e z.2.val).2) at hzy
    have h : r y = z.2.val := by
      apply e.injOn (hr _ hy).1 hz
      rw [(hr _ hy).2.1, hzy]
      exact Prod.ext ((he _ hz).trans z.2.property.2).symm rfl
    let y' : O := ⟨y, (hr y hy).2.2.mp (h.symm ▸ z.2.property.1)⟩
    exact ⟨⟨y', hy⟩, hy', Prod.ext ((hf y' hy).1.trans (congrArg Prod.fst hzy))
      (Subtype.ext ((hf y' hy).2.trans h))⟩

open Classical in
/-- Only the value near the closed exterior over zero will be used. -/
def productMap (r : X → X) (a : fibre p O) (y : O) : B × ↥(fibre p O) :=
  (p y.val, if h : r y.val ∈ fibre p O then ⟨r y.val, h⟩ else a)

omit [TopologicalSpace X] [NormedSpace ℝ B] in
theorem productMap_val (a : fibre p O) {y : O} (h : r y.val ∈ fibre p O) :
    (productMap r a y).2.val = r y.val := by
  simp only [productMap, dite_eq_left h]

/-- The local product property on the exterior itself, with one fixed
map throughout. Locally along the central fibre, the label must
determine membership of the exterior. In an interior chart the label may be constant. -/
theorem Regular.localProduct [CompleteSpace B] [CompleteSpace F] (hr : Regular A r)
    (a : fibre p O)
    (mark : ∀ x ∈ fibre p O, ∀ᶠ u : X × X in 𝓝 (x, x),
      label u.1 = label u.2 → (u.1 ∈ O ↔ u.2 ∈ O))
    (cover : ∀ x ∈ fibre p O, ∃ e ∈ A.atlas, x ∈ e.source)
    (h₀ : ∀ x ∈ fibre p O, ∀ᶠ y in 𝓝 x, p (r y) = 0) :
    IsLocalHomeomorphOn (productMap r a) {y : O | p y.val = 0} := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro x hx
  have h : x.val ∈ fibre p O := ⟨x.property, hx⟩
  obtain ⟨e, he, hxe⟩ := cover _ h
  obtain ⟨g, hg, hh⟩ := hr.coordinates he hxe hx (h₀ _ h)
  have ht : Tendsto r (𝓝 x.val) (𝓝 x.val) := by
    simpa only [hr.fixed _ hx] using (hr.continuous _ hx).tendsto
  have hm := (ht.prodMk_nhds tendsto_id).eventually (mark _ h)
  obtain ⟨U, hu, ho, hxu⟩ := mem_nhds_iff.mp
    ((g.open_source.eventually_mem hg).and (hh.and ((h₀ _ h).and hm)))
  refine ⟨Subtype.val ⁻¹' U, (ho.preimage continuous_subtype_val).mem_nhds hxu,
    restrict_embedding (r := r) (g := g) (A.base e he) ho (fun _ hy => (hu hy).1) ?_ ?_⟩
  · intro y hy
    obtain ⟨_, ⟨_, hye, heq, hmark⟩, _, hyz⟩ := hu hy
    exact ⟨hye, heq, hyz hmark⟩
  · intro y hy
    obtain ⟨_, ⟨hb, _, _, hmark⟩, hz, hyz⟩ := hu hy
    exact ⟨hb, productMap_val a ⟨(hyz hmark).mpr y.property, hz⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
