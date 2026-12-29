import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Simultaneous markings

Pull the marking covers of a finite family of halls back to the same
space. Each fibre consists of all tuples of markings over the given
point, so a previously specified tuple can be retained.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Joint

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {I X : Type} [TopologicalSpace X] {H : I → Hall}
    (b : ∀ i, C(X, (H i).Pt))

abbrev Space := {p : X × (∀ i, (H i).Mark) // ∀ i, (H i).loc (p.2 i) = b i p.1}

def loc (p : Space b) : X := p.val.1

def mark (i : I) : C(Space b, (H i).Mark) :=
  ⟨fun p => p.val.2 i, (continuous_apply i).comp continuous_subtype_val.snd⟩

theorem surjective : Function.Surjective (loc b) := by
  intro x
  choose m hm using fun i => (H i).surjective (b i x)
  exact ⟨⟨(x,m),hm⟩, rfl⟩

/-- Intersect the finitely many trivializing neighbourhoods. -/
theorem covering [Finite I] : IsCoveringMap (loc b) := by
  intro x
  let F (i : I) := ↥((H i).loc ⁻¹' {b i x})
  have : ∀ i, DiscreteTopology (F i) := fun i => ((H i).covering (b i x)).1
  choose V hx ho _ e he using fun i => ((H i).covering (b i x)).2
  let U := ⋂ i, b i ⁻¹' V i
  have o : IsOpen U := isOpen_iInter_of_finite fun i => (ho i).preimage (b i).continuous
  have inc (z : U) (i : I) : b i z.val ∈ V i := Set.mem_iInter.mp z.prop i
  let π (p : loc b ⁻¹' U) : U := ⟨loc b p.val, p.prop⟩
  let a (p : loc b ⁻¹' U) (i : I) : (H i).loc ⁻¹' V i :=
    ⟨mark b i p.val, by
      change (H i).loc (p.val.val.2 i) ∈ V i
      rw [p.val.prop]; exact inc (π p) i⟩
  let u (z : U) (i : I) : V i := ⟨b i z.val, inc z i⟩
  let d (v : U × (∀ i, F i)) (i : I) := (e i).symm (u v.1 i, v.2 i)
  have hd (v : U × (∀ i, F i)) (i : I) :
      (H i).loc (d v i) = b i v.1.val := by
    rw [← he]; unfold d; rw [Homeomorph.apply_symm_apply]
  let j (p : loc b ⁻¹' U) (i : I) : F i := (e i (a p i)).2
  have dj (p : loc b ⁻¹' U) (i : I) : d (π p, j p) i = a p i := by
    apply (e i).symm_apply_eq.mpr
    exact Prod.ext (Subtype.ext ((p.val.prop i).symm.trans (he i (a p i)).symm)) rfl
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ∀ i, F i)
  refine ⟨inferInstance, U, Set.mem_iInter.mpr hx, o,
    o.preimage (show Continuous (loc b) from continuous_subtype_val.fst),
    { toFun := fun p => (π p, j p)
      invFun := fun v => ⟨⟨(v.1.val, fun i => (d v i).val), hd v⟩, v.1.prop⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl
        (funext fun i => congrArg Subtype.val (dj p i))))
      right_inv := fun v => Prod.ext rfl (funext fun i =>
        congrArg Prod.snd ((e i).apply_symm_apply (u v.1 i,v.2 i)))
      continuous_toFun := by unfold π j a loc; fun_prop
      continuous_invFun := by unfold d u; fun_prop }, fun _ => rfl⟩

end
end SectionConjecture.LogBound.LegendreBlock.Joint
