import SectionConjecture.LogBound.PlaneAnchor.TwoComponents

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Filter Set Topology OAI.NumberTheory.Transcendence

/-- A finite normalization square separates the images of two nearby
branches except at the chosen common node. -/
theorem branch_separation {E R X N : Type} [Finite R] [TopologicalSpace N] [T2Space N]
    {a : R → E} {b : R → N} {i : E → X} {π : N → X} (sq : Excises a b i π)
    {f g : ℂ → N} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    {V : Set ℂ} (hV : V ∈ 𝓝 (0 : ℂ)) (fi : InjOn f V) (gi : InjOn g V)
    (ne : f 0 ≠ g 0) (same : π (f 0) = π (g 0)) :
    ∃ U ∈ 𝓝 (0 : ℂ), U ⊆ V ∧ InjOn (π ∘ f) U ∧ InjOn (π ∘ g) U ∧
      ∀ x ∈ U, ∀ y ∈ U, π (f x) = π (g y) ↔ x = 0 ∧ y = 0 := by
  have key (y y' : N) (h : π y = π y') : y = y' ∨ y ∈ range b ∧ y' ∈ range b := by
    by_cases hi : π y ∈ range i
    · obtain ⟨z, hz⟩ := hi
      obtain ⟨w, -, hw⟩ := sq.pull z y hz
      obtain ⟨w', -, hw'⟩ := sq.pull z y' (hz.trans h)
      exact .inr ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
    · exact .inl ((sq.lifts _ hi).unique rfl h.symm)
  have hS : (range b).Finite := Set.finite_range b
  have isolate (p : N) : ∃ A, IsOpen A ∧ p ∈ A ∧ ∀ q ∈ A, q ∈ range b → q = p := by
    refine ⟨(range b \ {p})ᶜ, ((hS.sdiff).isClosed).isOpen_compl, fun h => h.2 rfl, ?_⟩
    intro q hq hb
    by_contra hne
    exact hq ⟨hb, hne⟩
  obtain ⟨A₀, B₀, oA₀, oB₀, fA₀, gB₀, dAB⟩ := t2_separation ne
  obtain ⟨A₁, oA₁, fA₁, iA⟩ := isolate (f 0)
  obtain ⟨B₁, oB₁, gB₁, iB⟩ := isolate (g 0)
  have V0 : (0 : ℂ) ∈ V := mem_of_mem_nhds hV
  refine ⟨V ∩ f ⁻¹' (A₀ ∩ A₁) ∩ g ⁻¹' (B₀ ∩ B₁),
    inter_mem (inter_mem hV (hf.preimage_mem_nhds ((oA₀.inter oA₁).mem_nhds ⟨fA₀, fA₁⟩)))
      (hg.preimage_mem_nhds ((oB₀.inter oB₁).mem_nhds ⟨gB₀, gB₁⟩)),
    fun x hx => hx.1.1, ?_, ?_, ?_⟩
  · rintro x ⟨⟨xV, xA₀, xA₁⟩, -⟩ y ⟨⟨yV, yA₀, yA₁⟩, -⟩ h
    refine fi xV yV ?_
    rcases key _ _ h with h | ⟨hx, hy⟩
    · exact h
    · exact (iA _ xA₁ hx).trans (iA _ yA₁ hy).symm
  · rintro x ⟨⟨xV, -⟩, -, xB₁⟩ y ⟨⟨yV, -⟩, -, yB₁⟩ h
    refine gi xV yV ?_
    rcases key _ _ h with h | ⟨hx, hy⟩
    · exact h
    · exact (iB _ xB₁ hx).trans (iB _ yB₁ hy).symm
  · rintro x ⟨⟨xV, xA₀, xA₁⟩, -⟩ y ⟨⟨yV, -⟩, yB₀, yB₁⟩
    constructor
    · intro h
      rcases key _ _ h with h | ⟨hx, hy⟩
      · exact absurd (h ▸ xA₀) (Set.disjoint_left.mp dAB · yB₀)
      · exact ⟨fi xV V0 (iA _ xA₁ hx), gi yV V0 (iB _ yB₁ hy)⟩
    · rintro ⟨rfl, rfl⟩
      exact same

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
