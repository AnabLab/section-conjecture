import SectionConjecture.PartI.TensorCentreReduction
import SectionConjecture.PartI.TowerCart
import SectionConjecture.PartI.GenericBase

/-!
# Projection of the distinguished points

Project both specializations through the intermediate extension of constants.
This supports the Abel tests in Lemma 9.3 (`lem:fibre`).
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open scoped TensorProduct
open ConstantExtension

/-- Extending a rational point on the intermediate constant model to the larger
field and projecting to the original curve extends the original point. -/
theorem SmoothProjCurve.forgetCentre_specMap_liftCentre {K k₀ k : Type}
    [Field K] [Field k₀] [Field k] [Algebra K k₀] [Algebra K k] [Algebra k₀ k]
    [IsScalarTower K k₀ k] (X : SmoothProjCurve K) (q : spec K k₀ ⟶ X.toOver) :
    X.forgetCentre (specMap (Algebra.ofId k₀ k) ≫ X.liftCentre q) =
      specMap (IsScalarTower.toAlgHom K k₀ k) ≫ q := by
  ext1
  change ((specMap (Algebra.ofId k₀ k)).left ≫ baseChangePoint (AlgHom.id K k₀) q) ≫
    pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K k₀))) =
      (specMap (IsScalarTower.toAlgHom K k₀ k)).left ≫ q.left
  rw [Category.assoc, baseChangePoint, pullback.lift_fst]
  rfl

/-- Projecting the generic point of the geometric compositum to the original model
recovers its generic point evaluated in the ambient field. -/
theorem SmoothProjCurve.forgetCentre_geometricCoverGenericPoint {K F : Type}
    [Field K] [Field F] [Algebra K F] (E : IntermediateField F (Ω F))
    [IsScalarTower K E (Ω F)] (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver) :
    let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
    X.forgetCentre (specMap B.val ≫ geometricCoverGenericPoint E X η) =
      specMap (IsScalarTower.toAlgHom K E (Ω F)) ≫ η := by
  intro B
  let C := Kbar K F
  let : Algebra (C ⊗[K] E) B := geometricCoverTensorAlgebra (K := K) E
  let : IsScalarTower C (C ⊗[K] E) B := geometricCoverTensorMap_isScalarTower (K := K) E
  ext1
  change ((specMap B.val).left ≫ (tensorGenericPoint (k := C) (L := B) η).left) ≫
    pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K C))) =
      (specMap (IsScalarTower.toAlgHom K E (Ω F))).left ≫ η.left
  rw [Category.assoc]
  simp only [tensorGenericPoint, Over.homMk_left, tensorToBaseChange, Over.pullback_map_left,
    Category.assoc, pullback.lift_fst, SAV.spec, Over.mk_hom, pullbackSymmetry_hom_comp_fst_assoc,
    pullbackSpecIso_inv_snd_assoc]
  rw [← Spec.map_comp_assoc]
  change Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (inc (K := K) C B)) ≫ η.left =
    Spec.map (CommRingCat.ofHom (IsScalarTower.toAlgHom K E (Ω F)).toRingHom) ≫ η.left
  rw [← Spec.map_comp_assoc]
  apply congrArg (fun t ↦ Spec.map t ≫ η.left)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact geometricCoverTensorMap_inc (K := K) E

/-- The extension of a point over the algebraic closure of the ground field,
viewed in the ambient closure, is obtained by the canonical inclusion. -/
theorem SmoothProjCurve.forgetCentre_specMap_kbar {K F : Type}
    [Field K] [Field F] [Algebra K F] (X : SmoothProjCurve K)
    (q : spec K (Kbar K F) ⟶ X.toOver) :
    X.forgetCentre (specMap (Algebra.ofId (Kbar K F) (Ω F)) ≫ X.liftCentre q) =
      specMap (Kbar K F).val ≫ q :=
  X.forgetCentre_specMap_liftCentre q

end SectionConjecture
