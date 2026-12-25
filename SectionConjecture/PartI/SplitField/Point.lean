import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.PartI.LocalGoodModels

/-! # The Abel embedding of the base-changed pointed curve (draft §4) -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.SplitPieces

open LocalCover SmoothProjCurve

section Points

variable {k : Type} [Field k] {X : SmoothProjCurve k}
  (K : Type) [Field K] [Algebra k K]

/-- The extension of a local base point to the curve over an extension field. -/
def baseChangeLocalPoint (z : X.Point k) : (X.baseChangeCurve K).Point K :=
  extendPoint (Algebra.ofId k K) z ≫ (curveSelfIso (X := X.baseChangeCurve K)).inv

/-- `(V_K)_K ≅ V_K` of the tower `k → K → K` is the base change along the identity of `K`. -/
theorem towerIso_self (V : Over (Spec (.of k))) :
    towerIso K K V = baseChangeSelfIso ((baseChangeOver k K).obj V) := by
  apply Iso.ext
  ext1
  apply bc_ext (L := K)
  · exact towerIso_hom_fst V
  · rw [Over.w, Over.w]

private theorem abelEmbedding_baseChangeSelf (𝒥 : X.AbelJacobiSystem) (z : X.Point k) :
    (curveSelfIso (X := X.baseChangeCurve K)).inv ≫
      abelEmbedding (𝒥.baseChange K) (baseChangeLocalPoint K z) ≫
      (jacSelfIso (𝒥.baseChange K)).hom = 𝒥.abelJacobi K (extendPoint (Algebra.ofId k K) z) := by
  change _ ≫ (𝒥.baseChange K).abelJacobi K (baseChangeLocalPoint K z) ≫ _ = _
  rw [AbelJacobiSystem.baseChange_abelJacobi]
  simp only [AbelJacobiSystem.baseChangeAbelJacobi, toOverHom_avTowerIso_inv]
  change (baseChangeSelfIso (X.baseChange K)).inv ≫
    ((towerIso K K X.toOver).hom ≫
      𝒥.abelJacobi K ((extendPoint (Algebra.ofId k K) z ≫
        (baseChangeSelfIso (X.baseChange K)).inv) ≫ (towerIso K K X.toOver).hom) ≫
      (towerIso K K 𝒥.J.toOver).inv) ≫
    (baseChangeSelfIso (𝒥.J.baseChange K).toOver).hom = _
  simp only [towerIso_self, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (baseChangeSelfIso ((baseChangeOver k K).obj X.toOver)).inv ≫
    (baseChangeSelfIso ((baseChangeOver k K).obj X.toOver)).hom ≫
    𝒥.abelJacobi K (extendPoint (Algebra.ofId k K) z) ≫
    (baseChangeSelfIso ((baseChangeOver k K).obj 𝒥.J.toOver)).inv ≫
    (baseChangeSelfIso ((baseChangeOver k K).obj 𝒥.J.toOver)).hom = _
  rw [Iso.inv_hom_id_assoc]
  let e := baseChangeSelfIso ((baseChangeOver k K).obj 𝒥.J.toOver)
  exact (congrArg (𝒥.abelJacobi K (extendPoint (Algebra.ofId k K) z) ≫ ·) e.inv_hom_id).trans
    (Category.comp_id _)

/-- The Abel embedding at the extended point is the base change of the original Abel
embedding, after identifying each curve and Jacobian with its base change along the identity. -/
theorem mapped_abelEmbedding (𝒥 : X.AbelJacobiSystem) (z : X.Point k) :
    (baseChangeOver k K).map ((curveSelfIso (X := X)).inv ≫ abelEmbedding 𝒥 z ≫
      (jacSelfIso 𝒥).hom) =
      (curveSelfIso (X := X.baseChangeCurve K)).inv ≫
      abelEmbedding (𝒥.baseChange K) (baseChangeLocalPoint K z) ≫
      (jacSelfIso (𝒥.baseChange K)).hom := by
  rw [abelEmbedding_baseChangeSelf]
  have h := 𝒥.abelJacobi_baseChange k K (Algebra.ofId k K) z
    (extendPoint (Algebra.ofId k K) z) (extendPoint_left_baseChangeProj _ _)
  have hproj : bcFst K X.toOver ≫ (baseChangeSelfIso X.toOver).inv.left =
      baseChangeProj X.toOver (Algebra.ofId k K) := by
    rw [← baseChangeProj_bcFst X.toOver (Algebra.ofId k K)]
    change (baseChangeProj X.toOver (Algebra.ofId k K) ≫
      (baseChangeSelfIso X.toOver).hom.left) ≫ _ = _
    rw [Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id]
  apply Over.OverMorphism.ext
  apply bc_ext (L := K) (W := 𝒥.J.toOver)
  · change ((baseChangeOver k K).map ((baseChangeSelfIso X.toOver).inv ≫
      𝒥.abelJacobi k z ≫ (baseChangeSelfIso 𝒥.J.toOver).hom)).left ≫ bcFst K 𝒥.J.toOver =
        (𝒥.abelJacobi K (extendPoint (Algebra.ofId k K) z)).left ≫ bcFst K 𝒥.J.toOver
    rw [bcFst_map]
    simp only [Over.comp_left, reassoc_of% hproj]
    exact h
  · change ((baseChangeOver k K).map ((baseChangeSelfIso X.toOver).inv ≫
      𝒥.abelJacobi k z ≫ (baseChangeSelfIso 𝒥.J.toOver).hom)).left ≫
        ((baseChangeOver k K).obj 𝒥.J.toOver).hom =
      (𝒥.abelJacobi K (extendPoint (Algebra.ofId k K) z)).left ≫
        ((baseChangeOver k K).obj 𝒥.J.toOver).hom
    exact (Over.w _).trans (Over.w _).symm

end Points

end SectionConjecture.SplitPieces
