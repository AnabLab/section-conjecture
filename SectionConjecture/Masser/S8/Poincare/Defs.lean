import SectionConjecture.Masser.S4.Uniformization

/-!
# S8b. Restriction to a closed irreducible subgroup

The definition `ProjGroup.restrict` that the proofs of S8b build on. The module
`SectionConjecture.Masser.S8.Poincare` adds `poincare`, `isAlgHom_projection` and
`exists_height_map_le`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

variable {σ : Type} [Fintype σ]

/-- A closed irreducible subgroup of `E`, as an embedded group. -/
def ProjGroup.restrict (E : ProjGroup σ) (B : AddSubgroup E.G) (hc : IsClosed (E.ι '' B))
    (hi : IsIrreducible (E.ι '' B)) : ProjGroup σ where
  G := B
  ι := E.ι ∘ Subtype.val
  injective := E.injective.comp Subtype.val_injective
  isLocallyClosed := by
    rw [Set.range_comp, Subtype.range_coe]
    exact hc.isLocallyClosed
  isIrreducible := by
    rw [Set.range_comp, Subtype.range_coe]
    exact hi
  addLaw := by
    obtain ⟨J, hJ, a, b, F, hP, hh, hne, hrep⟩ := E.addLaw
    exact ⟨J, hJ, a, b, F, hP, hh, fun x y => hne x y, fun x y j h => hrep x y j h⟩
  negLaw := by
    obtain ⟨d, J, hJ, F, hP, hh, hne, hrep⟩ := E.negLaw
    exact ⟨d, J, hJ, F, hP, hh, fun x => hne x, fun x j h => hrep x j h⟩

end SectionConjecture.Masser
