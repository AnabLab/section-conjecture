import SectionConjecture.Masser.S8.Poincare.Defs

/-!
# S8b. API for the restriction of an embedded group to a closed irreducible subgroup

`ProjGroup.restrict` (`SectionConjecture.Masser.S8.Poincare.Defs`): a subgroup `B` of `E.G`
whose image is closed and irreducible is again a `ProjGroup` in the same projective space.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

variable {σ : Type} [Fintype σ]

namespace ProjGroup

variable (E : ProjGroup σ) (B : AddSubgroup E.G) (hc : IsClosed (E.ι '' B))
  (hi : IsIrreducible (E.ι '' B))

@[simp]
theorem restrict_ι (x : B) : (E.restrict B hc hi).ι x = E.ι x := rfl

theorem range_restrict_ι : Set.range (E.restrict B hc hi).ι = E.ι '' B := by
  change Set.range (E.ι ∘ Subtype.val) = _
  rw [Set.range_comp, Subtype.range_coe]

theorem restrict_isAbelian : (E.restrict B hc hi).IsAbelian := by
  rw [IsAbelian, range_restrict_ι]
  exact hc

end ProjGroup

end SectionConjecture.Masser
