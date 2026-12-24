import SectionConjecture.LogBound.SpecializedProjection.Coefficients

/-!
# Changing the embedding of the ground field

Equation (12.5). Only a finite part of each chart and of
the closed model enters the arithmetic formulas.
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open SpecializedProjection
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [Field M] [Algebra k M]

/-- A fixed finite list of coefficients suffices to re-evaluate
a chosen finite list of functions over the original k-algebra
structure. Only the specified functions have to match. -/
theorem reevaluate (s : Finset R) :
    ∃ W : Finset k, ∀ (ψ : k →+* M), (∀ a ∈ W, ψ a = algebraMap k M a) →
      ∀ q : R →ₐ[k] k, ∃ g : R →ₐ[k] M, ∀ r ∈ s, g r = ψ (q r) := by
  obtain ⟨_, W, -, h⟩ := transfer k s
  refine ⟨W, fun ψ hψ q => ?_⟩
  let e := algebraMap k M
  have hf : Fixed W e ψ := fun a ha => ⟨a, rfl, hψ a ha⟩
  obtain ⟨g, hg⟩ := h e ψ e.injective hf ((Algebra.ofId k M).comp q)
    (fun v _ => ⟨q v, rfl⟩)
  exact ⟨g, fun r hr => hg r hr (q r) rfl⟩

end
end SectionConjecture.LogBound.MarkedTransfer
