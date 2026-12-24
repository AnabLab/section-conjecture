import SectionConjecture.PartI.SplitField.Cover
import SectionConjecture.PartI.LocalCoverQuotient
import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.AbelJacobiBaseChange

/-! # Translation on the geometric cover in a tower of fields (draft §4) -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.SplitPieces

open LocalCover SmoothProjCurve AbelianVariety

variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k Ω]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))

private def structureHom (k : Type) [Field k] [Algebra k Ω] (Y : Over (Spec (.of Ω))) :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).obj Y ⟶ SAV.spec k Ω :=
  Over.homMk Y.hom rfl

private def constJac (Y : Over (Spec (.of Ω))) (t : (ofTC 𝒥.J).Point Ω) :
    Y ⟶ (baseChangeOver k Ω).obj 𝒥.J.toOver :=
  (homEquivMul Y 𝒥.J.toOver).symm (structureHom k Y ≫ ptHom 𝒥 t)

private theorem constJac_fst (Y : Over (Spec (.of Ω))) (t : (ofTC 𝒥.J).Point Ω) :
    (constJac 𝒥 Y t).left ≫ bcFst Ω 𝒥.J.toOver = Y.hom ≫ (Additive.toMul t).left := by
  have h := (homEquivMul Y 𝒥.J.toOver).apply_symm_apply
    (structureHom k Y ≫ ptHom 𝒥 t)
  exact congrArg Over.Hom.left h

private theorem homEquivMul_fst {Y : Over (Spec (.of Ω))} (G : Over (Spec (.of k)))
    [GrpObj G] (u : (Over.map sΩ).obj Y ⟶ G) :
    ((homEquivMul Y G).symm u).left ≫ bcFst Ω G = u.left :=
  congrArg Over.Hom.left ((homEquivMul Y G).apply_symm_apply u)

private theorem point_over_self (G : Over (Spec (.of k))) [GrpObj G] (t : SAV.spec k Ω ⟶ G) :
    (homEquivMul (SAV.spec k Ω) G).symm (specTower ≫ t) ≫ (baseChangeSelfIso G).hom = t := by
  apply Over.OverMorphism.ext
  exact (homEquivMul_fst (Y := SAV.spec k Ω) G (specTower ≫ t)).trans (Category.id_comp t.left)

private theorem pointMorph_self (t : (ofTC 𝒥.J).Point Ω) :
    pointMorph 𝒥 k t ≫ (jacSelfIso 𝒥).hom = ptHom 𝒥 t :=
  point_over_self 𝒥.J.toOver (ptHom 𝒥 t)

private abbrev jacCoord (N : ℕ) : cover 𝒥 z N ⟶ 𝒥.J.toOver :=
  toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom

private theorem translateT_jacCoord {N : ℕ} (t : Torsion 𝒥 Ω N) :
    translateT 𝒥 z t ≫ (baseChangeOver k Ω).map (jacCoord 𝒥 z N) =
      (baseChangeOver k Ω).map (jacCoord 𝒥 z N) *
        constJac 𝒥 ((baseChangeOver k Ω).obj (cover 𝒥 z N)) t := by
  have : IsMonHom (jacSelfIso 𝒥).hom := isMonHom_baseChangeSelf_hom 𝒥.J
  apply (homEquivMul _ 𝒥.J.toOver).injective
  rw [_root_.map_mul]
  unfold constJac
  rw [MulEquiv.apply_symm_apply]
  change (Over.map sΩ).map (translateT 𝒥 z t ≫ (baseChangeOver k Ω).map (jacCoord 𝒥 z N)) ≫
    projΩ Ω 𝒥.J.toOver = ((Over.map sΩ).map ((baseChangeOver k Ω).map (jacCoord 𝒥 z N)) ≫
      projΩ Ω 𝒥.J.toOver) * (sndΩ 𝒥 z Ω N ≫ ptHom 𝒥 t)
  rw [Functor.map_comp, Category.assoc, map_baseChange_projΩ]
  change (Over.map sΩ).map (translateΩ 𝒥 z Ω N t _) ≫ fstΩ 𝒥 z Ω N ≫
    toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom =
      (fstΩ 𝒥 z Ω N ≫ toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom) * _
  rw [map_translateΩ_fstΩ_assoc, translateBy_toJac_assoc, MonObj.mul_comp, Category.assoc,
    Category.assoc, pointMorph_self]
  rfl

variable [Algebra k K] [Algebra K Ω] [IsScalarTower k K Ω]

private theorem tower_const {Y Y' : Over (Spec (.of Ω))} (f : Y' ⟶ Y)
    (G : Over (Spec (.of k))) (t : Spec (.of Ω) ⟶ ((baseChangeOver k K).obj G).left)
    (u : Y' ⟶ (baseChangeOver K Ω).obj ((baseChangeOver k K).obj G))
    (v : Y ⟶ (baseChangeOver k Ω).obj G)
    (hu : u.left ≫ bcFst Ω ((baseChangeOver k K).obj G) = Y'.hom ≫ t)
    (hv : v.left ≫ bcFst Ω G = Y.hom ≫ t ≫ bcFst K G) :
    u ≫ (towerIso K Ω G).hom = f ≫ v := by
  apply Over.OverMorphism.ext
  apply bc_ext (L := Ω) (W := G)
  · rw [Over.comp_left, Over.comp_left, Category.assoc, towerIso_hom_fst, ← Category.assoc,
      hu, Category.assoc, Category.assoc f.left, hv, ← Category.assoc f.left, Over.w]
  · exact (Over.w _).trans (Over.w _).symm

private theorem constJac_tower {Y Y' : Over (Spec (.of Ω))} (f : Y' ⟶ Y)
    (t : (ofTC (𝒥.baseChange K).J).Point Ω) :
    constJac (𝒥.baseChange K) Y' t ≫ (avTowerOver K Ω 𝒥.J).hom =
      f ≫ constJac 𝒥 Y (AV.baseChangePointEquiv (k := K) (ofTC 𝒥.J) Ω t) := by
  refine tower_const f 𝒥.J.toOver (Additive.toMul t).left _ _ (constJac_fst _ _ _) ?_
  rw [constJac_fst]
  exact congrArg (Y.hom ≫ ·) (AV.baseChangePointEquiv_left (k := K) (ofTC 𝒥.J) Ω t)

private theorem cover_ext_geom {N : ℕ} {Y : Over (Spec (.of Ω))}
    {f g : Y ⟶ (baseChangeOver k Ω).obj (cover 𝒥 z N)}
    (hx : f ≫ (baseChangeOver k Ω).map (toCurve 𝒥 z N) =
      g ≫ (baseChangeOver k Ω).map (toCurve 𝒥 z N))
    (hj : f ≫ (baseChangeOver k Ω).map (jacCoord 𝒥 z N) =
      g ≫ (baseChangeOver k Ω).map (jacCoord 𝒥 z N)) : f = g := by
  apply hom_ext_projΩ
  apply LocalCover.hom_ext 𝒥 z
  · rw [Category.assoc, Category.assoc, ← map_baseChange_projΩ, ← Category.assoc,
      ← Functor.map_comp, hx, Functor.map_comp, Category.assoc, map_baseChange_projΩ]
  · apply (cancel_mono (jacSelfIso 𝒥).hom).mp
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    change (Over.map sΩ).map f ≫ projΩ Ω (cover 𝒥 z N) ≫ jacCoord 𝒥 z N =
      (Over.map sΩ).map g ≫ projΩ Ω (cover 𝒥 z N) ≫ jacCoord 𝒥 z N
    rw [← map_baseChange_projΩ, ← Category.assoc, ← Functor.map_comp, hj,
      Functor.map_comp, Category.assoc, map_baseChange_projΩ]

private abbrev curveCoord (N : ℕ) : cover 𝒥 z N ⟶ X.toOver :=
  toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom

private theorem compare_mul {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B X Y : C} [GrpObj X] [GrpObj Y] (a : A ⟶ A) (b : B ⟶ B) (c : A ⟶ B)
    {x u : A ⟶ X} {y v : B ⟶ Y} {i : X ⟶ Y} (hi : IsMonHom i)
    (hc : c ≫ y = x ≫ i) (ha : a ≫ x = x * u) (hb : b ≫ y = y * v)
    (hu : u ≫ i = c ≫ v) :
    (a ≫ c) ≫ y = (c ≫ b) ≫ y := by
  rw [Category.assoc, hc, ← Category.assoc, ha, MonObj.mul_comp, Category.assoc c, hb,
    MonObj.comp_mul, hc, hu]

/-- An isomorphism identifying the two projections of a cover after extending the
ground field intertwines the geometric actions of corresponding torsion points. -/
theorem translateT_of_projections {N : ℕ} (z' : (X.baseChangeCurve K).Point K)
    (c : (baseChangeOver K Ω).obj (cover (𝒥.baseChange K) z' N) ≅
      (baseChangeOver k Ω).obj (cover 𝒥 z N))
    (hx : c.hom ≫ (baseChangeOver k Ω).map (curveCoord 𝒥 z N) =
      (baseChangeOver K Ω).map (curveCoord (𝒥.baseChange K) z' N) ≫
        (towerIso K Ω X.toOver).hom)
    (hj : c.hom ≫ (baseChangeOver k Ω).map (jacCoord 𝒥 z N) =
      (baseChangeOver K Ω).map (jacCoord (𝒥.baseChange K) z' N) ≫
        (avTowerOver K Ω 𝒥.J).hom)
    (t' : Torsion (𝒥.baseChange K) Ω N) (t : Torsion 𝒥 Ω N)
    (ht : AV.baseChangePointEquiv (k := K) (ofTC 𝒥.J) Ω t'.val = t.val) :
    translateT (𝒥.baseChange K) z' t' ≫ c.hom = c.hom ≫ translateT 𝒥 z t := by
  apply cover_ext_geom 𝒥 z
  · apply (cancel_mono ((baseChangeOver k Ω).map (curveSelfIso (X := X)).hom)).mp
    have hh {k : Type} [Field k] [Algebra k Ω] {X : SmoothProjCurve k}
        (𝒥 : X.AbelJacobiSystem) (z : X.Point k) (t : Torsion 𝒥 Ω N) :
        translateT 𝒥 z t ≫ (baseChangeOver k Ω).map (curveCoord 𝒥 z N) =
          (baseChangeOver k Ω).map (curveCoord 𝒥 z N) := by
      rw [curveCoord, Functor.map_comp, translateT_toCurve_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    change translateT _ _ _ ≫ c.hom ≫ (baseChangeOver k Ω).map (curveCoord 𝒥 z N) =
      c.hom ≫ translateT 𝒥 z t ≫ (baseChangeOver k Ω).map (curveCoord 𝒥 z N)
    rw [hh 𝒥 z t, hx, ← Category.assoc, hh]
  · have hi : IsMonHom (avTowerOver K Ω 𝒥.J).hom := by
      rw [← toOverHom_avTowerIso_hom]
      infer_instance
    have hu := constJac_tower 𝒥 c.hom t'.val
    rw [ht] at hu
    exact compare_mul _ _ _ hi hj (translateT_jacCoord (𝒥.baseChange K) z' t')
      (translateT_jacCoord 𝒥 z t) hu

section Cover

variable (K)

private theorem map_coord {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B C₀ : C} {P Q : D} (p : A ⟶ B) (i : B ≅ C₀) (c : P ⟶ F.obj A)
    (q : P ⟶ Q) (j : Q ⟶ F.obj C₀)
    (h : c ≫ F.map p = q ≫ j ≫ F.map i.inv) :
    c ≫ F.map (p ≫ i.hom) = q ≫ j := by
  rw [F.map_comp, ← Category.assoc, h, Category.assoc, Category.assoc, ← F.map_comp,
    Iso.inv_hom_id, F.map_id, Category.comp_id]

/-- Comparison of the geometric covers through a tower of base changes. -/
def geometricCoverIso (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower k K Ω] (N : ℕ) :
    (baseChangeOver K Ω).obj (cover (𝒥.baseChange K) (baseChangeLocalPoint K z) N) ≅
      (baseChangeOver k Ω).obj (cover 𝒥 z N) :=
  (baseChangeOver K Ω).mapIso (coverBaseChangeIso K 𝒥 z N) ≪≫
    towerIso K Ω (cover 𝒥 z N)

/-- Translation by a torsion point on the base-changed cover coincides with
translation by its image on the original cover (draft §4, lines 52–62). -/
theorem geometricCoverIso_translateT {N : ℕ} (t' : Torsion (𝒥.baseChange K) Ω N)
    (t : Torsion 𝒥 Ω N) (ht : AV.baseChangePointEquiv (k := K) (ofTC 𝒥.J) Ω t'.val = t.val) :
    translateT (𝒥.baseChange K) (baseChangeLocalPoint K z) t' ≫
        (geometricCoverIso K 𝒥 z Ω N).hom =
      (geometricCoverIso K 𝒥 z Ω N).hom ≫ translateT 𝒥 z t := by
  refine translateT_of_projections 𝒥 z _ _ ?_ ?_ t' t ht
  · have h : (coverBaseChangeIso K 𝒥 z N).hom ≫ (baseChangeOver k K).map (curveCoord 𝒥 z N) =
        curveCoord (𝒥.baseChange K) (baseChangeLocalPoint K z) N := by
      exact map_coord (baseChangeOver k K) (toCurve 𝒥 z N) (curveSelfIso (X := X))
        (coverBaseChangeIso K 𝒥 z N).hom _ (curveSelfIso (X := X.baseChangeCurve K)).hom
        (coverBaseChangeIso_hom_toCurve K 𝒥 z N)
    rw [geometricCoverIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      ← towerIso_hom_naturality, ← Category.assoc, ← Functor.map_comp, h]
  · have h : (coverBaseChangeIso K 𝒥 z N).hom ≫ (baseChangeOver k K).map (jacCoord 𝒥 z N) =
        jacCoord (𝒥.baseChange K) (baseChangeLocalPoint K z) N := by
      exact map_coord (baseChangeOver k K) (toJac 𝒥 z N) (jacSelfIso 𝒥)
        (coverBaseChangeIso K 𝒥 z N).hom _ (jacSelfIso (𝒥.baseChange K)).hom
        (coverBaseChangeIso_hom_toJac K 𝒥 z N)
    rw [geometricCoverIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      ← towerIso_hom_naturality, ← Category.assoc, ← Functor.map_comp, h]
    rfl

end Cover

end SectionConjecture.SplitPieces
