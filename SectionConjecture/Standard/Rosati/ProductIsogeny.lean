import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Degree
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty

/-!
# Isogenies on one factor of a product

Both product maps are base changes of the original isogeny. Their degrees are
the same finite flat rank, including in positive characteristic.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati

variable {k : Type} [Field k] {B D : AGp (Sp k)} {f : B ⟶ D}

private theorem isogeny_degree_of_isPullback {X Y : AGp (Sp k)} {g : X ⟶ Y}
    (hf : AGp.Isogeny f) {p : X.alg.X ⟶ B.alg.X} {q : Y.alg.X ⟶ D.alg.X}
    (sq : IsPullback p g.alg.hom f.alg.hom q) :
    AGp.Isogeny g ∧ g.degree = f.degree := by
  refine ⟨⟨MorphismProperty.of_isPullback sq hf.finite,
    MorphismProperty.of_isPullback sq hf.flat, MorphismProperty.of_isPullback sq hf.surj⟩, ?_⟩
  have := hf.flat
  have := hf.finite
  rw [AGp.Hom.degree, Scheme.Hom.finrank_of_isPullback _ _ _ _ sq]
  exact hf.finrank _

/-- An isogeny on the second factor has the same degree on the product. -/
theorem isogeny_id_prodMap (A : AGp (Sp k)) (hf : AGp.Isogeny f) :
    AGp.Isogeny (AGp.prodMap (𝟙 A) f) ∧ (AGp.prodMap (𝟙 A) f).degree = f.degree := by
  refine isogeny_degree_of_isPullback hf (p := (AGp.snd A B).alg.hom)
    (q := (AGp.snd A D).alg.hom) ?_
  rw [AGp.prodMap_alg, AGp.id_alg, AGp.snd_alg, AGp.snd_alg]
  exact (SFT.isPullback_id_prodMap A.alg f.alg).flip

/-- An isogeny on the first factor has the same degree on the product. -/
theorem isogeny_prodMap_id (A : AGp (Sp k)) (hf : AGp.Isogeny f) :
    AGp.Isogeny (AGp.prodMap f (𝟙 A)) ∧ (AGp.prodMap f (𝟙 A)).degree = f.degree := by
  refine isogeny_degree_of_isPullback hf (p := (AGp.fst B A).alg.hom)
    (q := (AGp.fst D A).alg.hom) ?_
  rw [AGp.prodMap_alg, AGp.id_alg, AGp.fst_alg, AGp.fst_alg]
  exact (SFT.isPullback_prodMap_id f.alg A.alg).flip

end SectionConjecture.Standard.Rosati
