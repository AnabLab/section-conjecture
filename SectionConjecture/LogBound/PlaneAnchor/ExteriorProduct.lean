import SectionConjecture.LogBound.PlaneAnchor.ExteriorCoordinates
import SectionConjecture.LogBound.PlaneAnchor.ExteriorTube

/-!
# The common marked exterior over the smoothing parameter

C2, step 5. Take the part outside the open node boxes, retaining
the boundary. On a closed parameter ball it is proper over the
parameter space. Its charts extend over the seams in the ambient
family. The resulting transport of the central exterior is joint
in the point and the parameter and preserves every prescribed label.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Set Filter Topology

variable {X B F L : Type} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : X → B} {label : X → L} {A : Charts B F p label}
  {O : Set X} {r : X → X}

omit [T2Space X] in
private theorem central (hr : Regular A r) (a : fibre p O) :
    BijOn (productMap r a) ((fun y : O => p y.val) ⁻¹' {0}) ({0} ×ˢ univ) := by
  have hf (y : O) (hy : p y.val = 0) : (productMap r a y).2.val = y.val := by
    rw [productMap_val a (show r y.val ∈ fibre p O by
      rw [hr.fixed _ hy]
      exact ⟨y.property, hy⟩), hr.fixed _ hy]
  refine ⟨fun _ h => ⟨h, trivial⟩, ?_, ?_⟩
  · intro y hy z hz he
    exact Subtype.ext ((hf y hy).symm.trans
      ((congrArg (fun u => u.2.val) he).trans (hf z hz)))
  · intro y hy
    let z : O := ⟨y.2.val, y.2.property.1⟩
    exact ⟨z, y.2.property.2, Prod.ext (y.2.property.2.trans (Eq.symm hy.1))
      (Subtype.ext (hf z y.2.property.2))⟩

omit [T2Space X] [NormedSpace ℝ B] in
private theorem compact_fibre (hp : IsProperMap (fun y : O => p y.val)) :
    IsCompact (fibre p O) := by
  have h := (hp.isCompact_preimage (isCompact_singleton (x := (0 : B)))).image
    continuous_subtype_val
  convert h using 1
  ext x
  constructor
  · exact fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩

/-- The marked exterior as a continuous family of parametrizations
from the central exterior, over one neighbourhood of zero. -/
theorem Charts.product [FiniteDimensional ℝ B] [FiniteDimensional ℝ F]
    (A : Charts B F p label) (hp : IsProperMap (fun y : O => p y.val))
    (ha : (fibre p O).Nonempty)
    (mark : ∀ x ∈ fibre p O, ∀ᶠ u : X × X in 𝓝 (x, x),
      label u.1 = label u.2 → (u.1 ∈ O ↔ u.2 ∈ O))
    (cover : ∀ x ∈ fibre p O, ∃ e ∈ A.atlas, x ∈ e.source) :
    ∃ U : Set B, IsOpen U ∧ 0 ∈ U ∧
      ∃ M : C(↥U × ↥(fibre p O), X),
        (∀ s z, p (M (s, z)) = s.val ∧ label (M (s, z)) = label z.val ∧
          (s.val = 0 → M (s, z) = z.val)) ∧
        (∀ s, Function.Injective (fun z => M (s, z))) ∧
        ∀ s y, (∃ z, M (s, z) = y) ↔ y ∈ O ∧ p y = s.val := by
  let q := fun y : O => p y.val
  obtain ⟨x, hx⟩ := ha
  let a : fibre p O := ⟨x, hx⟩
  obtain ⟨r, hr, h₀⟩ := A.retraction (compact_fibre hp) (fun _ hx => hx.2) cover
  obtain ⟨V, hV, hv, _, e, he⟩ := exists_product_tube hp (hr.localProduct a mark cover h₀)
    (central hr a) (fun _ _ => Eventually.of_forall fun _ => rfl)
  have good : ∀ᶠ s in 𝓝 (0 : B), ∀ y ∈ q ⁻¹' {s},
      label y.val = label (productMap r a y).2.val ∧
      (q y = 0 → y.val = (productMap r a y).2.val) := by
    apply hp.isClosedMap.eventually_nhds_fiber
    intro y hy
    have hy' : y.val ∈ fibre p O := ⟨y.property, hy⟩
    have ht : Tendsto r (𝓝 y.val) (𝓝 y.val) := by
      simpa only [hr.fixed _ hy'.2] using (hr.continuous _ hy'.2).tendsto
    have hm := (ht.prodMk_nhds tendsto_id).eventually (mark y.val hy')
    have hj := continuous_subtype_val.tendsto y
    filter_upwards [hj.eventually hm, hj.eventually (hr.marked _ hy'.2),
      hj.eventually (h₀ _ hy')] with z hz hl h₁
    have hzr : r z.val ∈ fibre p O := ⟨(hz hl).mpr z.property, h₁⟩
    rw [productMap_val a hzr]
    exact ⟨hl.symm, fun h => (hr.fixed _ h).symm⟩
  obtain ⟨U, hu, ho, hU⟩ := mem_nhds_iff.mp ((hV.eventually_mem hv).and good)
  let j : U → V := inclusion (fun _ h => (hu h).1)
  let F₀ := fun t : ↥U × ↥(fibre p O) => e.symm (j t.1, t.2)
  have hF : Continuous F₀ :=
    e.symm.continuous.comp (((show Continuous j from continuous_inclusion _) |>.comp continuous_fst).prodMk continuous_snd)
  have meas (s : U) (z : fibre p O) : p (F₀ (s, z)).val.val = s.val ∧
      (productMap r a (F₀ (s, z)).val).2 = z := by
    obtain ⟨h₁, h₂⟩ := he (F₀ (s, z))
    rw [show e (F₀ (s, z)) = (j s, z) from e.apply_symm_apply _] at h₁ h₂
    exact ⟨h₂.symm, congrArg Prod.snd h₁.symm⟩
  let M : C(↥U × ↥(fibre p O), X) :=
    ⟨fun t => (F₀ t).val.val, continuous_subtype_val.comp (continuous_subtype_val.comp hF)⟩
  refine ⟨U, ho, hU, M, ?_, ?_, ?_⟩
  · intro s z
    obtain ⟨hb, hz⟩ := meas s z
    have h := (hu s.property).2 (F₀ (s, z)).val hb
    rw [hz] at h
    exact ⟨hb, h.1, fun h₀ => h.2 (hb.trans h₀)⟩
  · intro s z z' h
    have hh : F₀ (s, z) = F₀ (s, z') := Subtype.ext (Subtype.ext h)
    exact congrArg Prod.snd (e.symm.injective hh)
  · intro s y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(F₀ (s, z)).val.property, (meas s z).1⟩
    · rintro ⟨hy, hb⟩
      let t : ↥(q ⁻¹' V) := ⟨⟨y, hy⟩, show p y ∈ V from hb.symm ▸ (hu s.property).1⟩
      have heq : j s = (e t).1 := Subtype.ext (hb.symm.trans (he t).2.symm)
      refine ⟨(e t).2, ?_⟩
      change (e.symm (j s, (e t).2)).val.val = y
      rw [heq, Prod.mk.eta, e.symm_apply_apply]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
