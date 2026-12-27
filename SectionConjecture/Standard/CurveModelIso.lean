import SectionConjecture.Standard.ModelMorphism

/-! # Uniqueness of the smooth projective model of a curve function field -/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

/-- Two models of a curve function field `F` are isomorphic: the identity of `F` extends to
morphisms of models both ways (`exists_unique_model_hom`), and their composites are identities
by uniqueness. -/
theorem _root_.SectionConjecture.SmoothProjCurve.nonempty_iso_of_models {K F : Type} [Field K]
    [Field F] [Algebra K F] (X X' : SmoothProjCurve K) (g : SAV.spec K F ⟶ X.toOver)
    (hg : Flat g.left ∧ Mono g.left)
    (g' : SAV.spec K F ⟶ X'.toOver) (hg' : Flat g'.left ∧ Mono g'.left) :
    Nonempty (X.toOver ≅ X'.toOver) := by
  obtain ⟨m, hm, -⟩ := exists_unique_model_hom X X' g hg g' hg' (AlgHom.id K F)
  obtain ⟨m', hm', -⟩ := exists_unique_model_hom X' X g' hg' g hg (AlgHom.id K F)
  obtain ⟨u, -, hu⟩ := exists_unique_model_hom X X g hg g hg (AlgHom.id K F)
  obtain ⟨u', -, hu'⟩ := exists_unique_model_hom X' X' g' hg' g' hg' (AlgHom.id K F)
  rw [SAV.specMap_id, Category.id_comp] at hm hm'
  refine ⟨⟨m, m', ?_, ?_⟩⟩
  · refine (hu _ ?_).trans (hu _ ?_).symm
    · change g ≫ m ≫ m' = _
      rw [← Category.assoc, hm, hm', SAV.specMap_id, Category.id_comp]
    · change g ≫ 𝟙 _ = _
      rw [SAV.specMap_id, Category.id_comp, Category.comp_id]
  · refine (hu' _ ?_).trans (hu' _ ?_).symm
    · change g' ≫ m' ≫ m = _
      rw [← Category.assoc, hm', hm, SAV.specMap_id, Category.id_comp]
    · change g' ≫ 𝟙 _ = _
      rw [SAV.specMap_id, Category.id_comp, Category.comp_id]

end SectionConjecture.Standard
