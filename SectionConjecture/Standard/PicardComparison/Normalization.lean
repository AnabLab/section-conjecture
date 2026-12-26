import SectionConjecture.Standard.PicZeroTranslates
import SectionConjecture.Standard.ReducedCurvePicZero
import SectionConjecture.Standard.NormalModelJacobian

/-!
# Normalization of the Picard action

For the comparison on the special fibre in step 5 of #2313 (Lemma 4.1), the two
rigidifications need not be at the same point. Changing the point and normalizing the
universal bundle gives an isomorphism intertwining the two actions by pullback.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

namespace SectionConjecture.PicardComparison

open ReducedCurve (normalize_normalize normalize_restrictLine_normalize)

variable {k : Type} [Field k] {Y : SchFT k} {x y : star k ⟶ Y}
  {D E : AGp (Sp k)} {P : Lines Y (PicCore.over D.alg)} {Q : Lines Y (PicCore.over E.alg)}

/-- A classifying map is determined by the pullback of the universal bundle. -/
theorem hom_ext (r : RepresentsZero Y x D P) {T : Over (Sp k)}
    {f g : T ⟶ PicCore.over D.alg} (h : specializeLine Y f P = specializeLine Y g P) :
    f = g :=
  (r.universal _ (Neutral.specialize r.neutral f) (r.based.specialize f)).unique rfl h.symm

private lemma intertwine {T U : Over (Sp k)} {M : Lines Y T} {N : Lines Y U}
    (e : T ⟶ U) (he : specializeLine Y e N = PicCore.normalize y M)
    (α : Y ⟶ Y) (b : T ⟶ T) (a : U ⟶ U)
    (hb : specializeLine Y b M = PicCore.normalize x (restrictLine α M))
    (ha : specializeLine Y a N = PicCore.normalize y (restrictLine α N)) :
    specializeLine Y (b ≫ e) N = specializeLine Y (e ≫ a) N := by
  rw [← specializeLine_specializeLine, ← specializeLine_specializeLine, he,
    specialize_normalize, hb, normalize_normalize, ha, specialize_normalize, specialize_restrict,
    he, normalize_restrictLine_normalize]

/-- The identification given by the normalized universal family intertwines the actions
classified by pullback along `α`, even when the two points are different. -/
theorem exists_iso_action (r : RepresentsZero Y x D P) (s : RepresentsZero Y y E Q) :
    ∃ e : D.over ≅ E.over, IsMonHom e.hom ∧
      ∀ (α : Y ⟶ Y) (b : D.over ⟶ D.over) (a : E.over ⟶ E.over),
        specializeLine Y b P = PicCore.normalize x (restrictLine α P) →
        specializeLine Y a Q = PicCore.normalize y (restrictLine α Q) →
        b ≫ e.hom = e.hom ≫ a := by
  obtain ⟨f, hf⟩ := (r.rebase y).exists_iso s
  let e : D.over ≅ E.over :=
    { hom := f.hom.asOver
      inv := f.inv.asOver
      hom_inv_id := by rw [← AGp.asOver_comp, f.hom_inv_id, AGp.asOver_id]
      inv_hom_id := by rw [← AGp.asOver_comp, f.inv_hom_id, AGp.asOver_id] }
  have he : specializeLine Y e.hom Q = PicCore.normalize y P := hf
  refine ⟨e, inferInstanceAs (IsMonHom f.hom.asOver), fun α b a hb ha ↦ hom_ext s ?_⟩
  exact intertwine e.hom he α b a hb ha

end SectionConjecture.PicardComparison
