import SectionConjecture.Standard.RelativePicZero

/-!
# Compatibility of the Abel family with a tower of base changes

In the generic comparison of step 5 of #2313 (Lemma 4.1), the ground field
and its extensions both map to the valuation base. The Abel family classified on
the first fibre determines the family on every further fibre.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

namespace SectionConjecture.PicardComparison

open JacobianExistence (abelFamily)
open RelPic (pairMap)

variable {S : Scheme.{0}} {X A : SFT S}
  {K L : Type} [Field K] [Field L] {i : Sp K ⟶ S} {j : Sp L ⟶ S} {v : Sp L ⟶ Sp K}
  {Y D : SchFT K} {Z E : SchFT L}

/-- Classifying an Abel family commutes with extension of the ground field.
Only the two maps to the original parameter scheme need to agree. -/
theorem baseLine_abel {P : RelPic.Lines X (RelPic.over A)}
    (c : SFT.Cart i Y X) (d : SFT.Cart i D A)
    (c' : SFT.Cart j Z X) (d' : SFT.Cart j E A) (a : SFT.Cart v Z Y)
    (hc : a.hom ≫ c.hom = c'.hom)
    {x : star K ⟶ Y} {y : star L ⟶ Z} (hy : y.hom ≫ a.hom = v ≫ x.hom)
    [Smooth Y.π] [Smooth Z.π] (hd : ∀ z, Y.π.rdim z = 1) (hd' : ∀ z, Z.π.rdim z = 1)
    {b : PicCore.over Y ⟶ PicCore.over D} {b' : PicCore.over Z ⟶ PicCore.over E}
    (hb : b'.left ≫ d'.hom = a.hom ≫ b.left ≫ d.hom)
    (h : specializeLine Y b (RelPic.baseLine c d P) = abelFamily Y x) :
    specializeLine Z b' (RelPic.baseLine c' d' P) = abelFamily Z y := by
  have hp : (pairMap a).picMap (abelFamily Y x) = abelFamily Z y := by
    obtain ⟨hM, hσ, hΔ⟩ := (Z.π.cut_diagonal hd').choose_spec.choose_spec
    have h' := RelPic.baseLine_abelFamily x hd a hy hM hσ hΔ
    rw [RelPic.baseLine_eq_pairMap] at h'
    rw [abelFamily, dite_eq_left (show Smooth Y.π ∧ ∀ z, Y.π.rdim z = 1 from ⟨inferInstance, hd⟩),
      abelFamily, dite_eq_left (show Smooth Z.π ∧ ∀ z, Z.π.rdim z = 1 from ⟨inferInstance, hd'⟩)]
    exact h'
  rw [← hp, ← h, RelPic.specialize_baseLine, RelPic.specialize_baseLine]
  simp only [RelPic.promote_apply, RelPic.specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · simp only [Category.assoc, RelPic.changeParam_fst, RelPic.promoteIso_fst,
      RelPic.pairMap_fst_assoc, hc]
  · simp only [Category.assoc, RelPic.changeParam_snd, RelPic.promoteIso_snd_assoc,
      RelPic.pairMap_snd_assoc, Over.comp_left]
    exact congrArg (pullback.snd _ _ ≫ ·) hb

end SectionConjecture.PicardComparison
