import SectionConjecture.LogBound.PlaneAnchor.CutProduct

/-!
# Trivializing the completed exterior with the prescribed seams

The central exterior itself is the parameter space for all the old parts.
A single marked rim point suffices to see that this space is nonempty.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts

open Smoothing.Exterior Set Filter Topology

variable {S G E X : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [T2Space X]
    {F : Pencil S G} {A : E → Chart S G} {U K : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}

/-- One chart per central exterior point suffices. The product can be taken
inside the parameter set used to construct the smaller cuts. -/
theorem product_at [NormedSpace ℝ S] [NormedSpace ℝ G]
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ G] [Nonempty E]
    {b : S × G × ℂ} (hK : K ∈ 𝓝 b)
    (proper : IsProperMap (fun x : H.exterior π j => π x.val))
    (rim : ∀ i z, H.rim j i b z ∈ fibreAt π (H.exterior π j) b)
    (a : fibreAt π (H.exterior π j) b →
      OpenPartialHomeomorph X ((S × G × ℂ) × ℂ))
    (cover : ∀ x, x.val ∈ (a x).source)
    (base : ∀ i x, x ∈ (a i).source → (a i x).1 = π x)
    (change : ∀ i k x, x ∈ (a i).source → x ∈ (a k).source →
      ContDiffAt ℝ 1 (a k ∘ (a i).symm) (a i x))
    (adapted : ∀ i, SeamChart π (H.exterior π j) (H.rim j) (a i)) :
    ∃ V : Set (S × G × ℂ), IsOpen V ∧ b ∈ V ∧
      ∃ P : H.Product π j V (fibreAt π (H.exterior π j) b),
        (∀ s o, s.val = b → P.map (s, o) = o.val) ∧
        ∀ i z, (P.label i z).val = H.rim j i b z := by
  obtain ⟨i⟩ := ‹Nonempty E›
  have ne : (fibreAt π (H.exterior π j) b).Nonempty :=
    ⟨_, rim (i, false) 1⟩
  obtain ⟨W, ho, hb, M, hm, hi, hr, he⟩ := seam_product_at b (range a)
    (by rintro _ ⟨k, rfl⟩; exact base k)
    (by rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩; exact change k l)
    (by rintro _ ⟨k, rfl⟩; exact adapted k) proper ne
    (fun x hx => ⟨a ⟨x, hx⟩, mem_range_self _, cover ⟨x, hx⟩⟩) rim
  let V := W ∩ interior K
  let f : C(↥V, ↥W) :=
    ⟨fun s => ⟨s.val, s.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  exact ⟨V, ho.inter isOpen_interior, ⟨hb, mem_interior_iff_mem_nhds.mpr hK⟩,
    ⟨fun _ hx => interior_subset hx.2, M.comp (f.prodMap (ContinuousMap.id _)),
      fun s o => (hm (f s) o).1, fun s => hi (f s), fun s => hr (f s),
      fun k z => ⟨_, rim k z⟩, fun s => he (f s)⟩,
    fun s o => (hm (f s) o).2, fun _ _ => rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts
