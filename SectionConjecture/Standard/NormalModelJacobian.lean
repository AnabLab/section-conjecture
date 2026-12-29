import SectionConjecture.Standard.RelativePicZero
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Standard.CurveNormalModels

/-!
# Comparing a pointed Picard representative with the Jacobian

In step 3 of S1 (Lemma 4.1), the same Albanese comparison identifies the connected
Picard scheme on the generic fibre and on the positive-genus residue curves.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped CategoryTheory.MonObj CategoryTheory.Obj

variable {K : Type} [Field K]

/-- The Albanese property at a rational point over the original field, after removing
the two identity base changes in the Abel–Jacobi system. -/
theorem SmoothProjCurve.isAlbanese_ground (C : SmoothProjCurve K) (𝒥 : C.AbelJacobiSystem)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ C.toOver) :
    AbelianVariety.IsAlbanese x ((baseChangeSelfIso C.toOver).inv ≫
      𝒥.abelJacobi K (x ≫ (baseChangeSelfIso C.toOver).inv) ≫
      (baseChangeSelfIso 𝒥.J.toOver).hom) := by
  let eC : C.toOver ≅ C.baseChange K := (baseChangeSelfIso C.toOver).symm
  let eJ : (𝒥.J.baseChange K).toOver ≅ 𝒥.J.toOver := baseChangeSelfIso 𝒥.J.toOver
  have heJ : η[(𝒥.J.baseChange K).toOver] ≫ eJ.hom = η[𝒥.J.toOver] := by
    apply Over.OverMorphism.ext
    change η[(𝒥.J.baseChange K).toOver].left ≫ SmoothProjCurve.baseChangeFst 𝒥.J K =
      η[𝒥.J.toOver].left
    rw [unit_left_fst, spec_algebraMap_self, Category.id_comp]
  let E : 𝒥.J.baseChange K ≅ 𝒥.J :=
    { hom := (Hom.equivPointed _ _).symm ⟨eJ.hom, heJ⟩
      inv := (Hom.equivPointed _ _).symm ⟨eJ.inv, by rw [Iso.comp_inv_eq]; exact heJ.symm⟩
      hom_inv_id := Hom.toOverHom_injective (by
        rw [Hom.toOverHom_comp, Hom.toOverHom_equivPointed_symm_apply,
          Hom.toOverHom_equivPointed_symm_apply, Hom.toOverHom_id]
        exact eJ.hom_inv_id)
      inv_hom_id := Hom.toOverHom_injective (by
        rw [Hom.toOverHom_comp, Hom.toOverHom_equivPointed_symm_apply,
          Hom.toOverHom_equivPointed_symm_apply, Hom.toOverHom_id]
        exact eJ.inv_hom_id) }
  exact isAlbanese_iso_comp eC (x₀' := x) rfl
    ((𝒥.isAlbanese K (x ≫ eC.hom)).of_iso E)

private theorem exists_ground_albanese (C : SmoothProjCurve K) (𝒥 : C.AbelJacobiSystem)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ C.toOver) :
    ∃ a : C.toOver ⟶ 𝒥.J.toOver, AbelianVariety.IsAlbanese x a := by
  exact ⟨_, C.isAlbanese_ground 𝒥 x⟩

open JacobianExistence

/-- The isomorphism from a pointed Albanese variety to the Picard representative
identifies the given map with the one classifying the normalized Abel family. -/
theorem exists_abel_iso {Y : SchFT K} [Smooth Y.π] [IsProper Y.π] [GeometricallyConnected Y.π]
    (hd : ∀ z, Y.π.rdim z = 1) {q : PicCore.star K ⟶ Y} {D : AGp (Sp K)} (hD : D.AbVar)
    {P : PicCore.Lines Y (PicCore.over D.alg)} (r : PicCore.RepresentsZero Y q D P)
    {J : AbelianVariety K} {j : PicCore.over Y ⟶ J.toOver}
    (hj : AbelianVariety.IsAlbanese (Over.homMk q.hom q.over : 𝟙_ (Over (Sp K)) ⟶ PicCore.over Y) j) :
    ∃ e : J.toOver ≅ D.over, IsMonHom e.hom ∧
      PicCore.specializeLine Y (j ≫ e.hom) P = abelFamily Y q := by
  have hn : PicCore.Neutral Y (abelFamily Y q) := by
    apply PicCore.neutral_of_conn (y := q)
    rw [← PicCore.fiberEquiv_specialize, specializeLine_abelFamily, map_zero]
  have hb : PicCore.Based Y q (abelFamily Y q) := by
    classical
    unfold abelFamily
    split_ifs with h
    · exact PicCore.based_normalize _ _
    · exact (h ⟨inferInstance, hd⟩).elim
  obtain ⟨a, ha, -⟩ := r.universal _ hn hb
  let α : Y ⟶ D.alg := ⟨a.left, Over.w a⟩
  have tc := isAlbanese_asTC (isAlbanese_of_abelFamily Y hd hD r (α := α) ha)
  let i := hj.uniqueUpToIso tc
  refine ⟨AbelianVariety.isoToOver i, inferInstanceAs (IsMonHom (Hom.toOverHom i.hom)), ?_⟩
  have hi : j ≫ Hom.toOverHom i.hom = PicCore.toOver α := hj.comp_uniqueUpToIso_hom tc
  exact (congrArg (fun f ↦ PicCore.specializeLine Y f P) hi).trans ha

/-- Identify a pointed Picard representative with the given Jacobian by uniqueness of
the Albanese variety. The model of the curve may differ by an isomorphism. -/
theorem SmoothProjCurve.exists_picZeroIso_of_iso (C : SmoothProjCurve K)
    (𝒥 : C.AbelJacobiSystem) (Y : SchFT K) [Smooth Y.π] [IsProper Y.π]
    [GeometricallyConnected Y.π] (hd : ∀ z, Y.π.rdim z = 1) (e : Over.mk Y.π ≅ C.toOver)
    {q : PicCore.star K ⟶ Y} {D : AGp (Sp K)} (hD : D.AbVar)
    {P : PicCore.Lines Y (PicCore.over D.alg)} (r : PicCore.RepresentsZero Y q D P) :
    ∃ θ : D.over ≅ (ofTC 𝒥.J).sch, IsMonHom θ.hom := by
  let x : 𝟙_ (Over (Spec (.of K))) ⟶ PicCore.over Y := Over.homMk q.hom q.over
  obtain ⟨f, hf⟩ := exists_ground_albanese C 𝒥 (x ≫ e.hom)
  obtain ⟨i, hi, -⟩ := exists_abel_iso hd hD r (isAlbanese_iso_comp e (x₀' := x) rfl hf)
  exact ⟨i.symm, inferInstanceAs (IsMonHom i.inv)⟩

end SectionConjecture

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory
  TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.SmoothProjCurve.NormalModel

private def pullbackAGp {S T : Scheme.{0}} (J : AGp T) (u : S ⟶ T) : AGp S :=
  have : IsSFT ((Over.pullback u).obj J.over).hom :=
    inferInstanceAs (IsSFT (pullback.snd J.alg.π u))
  AGp.fromCommOver ((Over.pullback u).obj J.over)

private theorem pullbackAGp_group {S T : Scheme.{0}} (J : AGp T) (u : S ⟶ T) :
    ((pullbackAGp J u).overGrp : GrpObj ((Over.pullback u).obj J.over)) =
      Functor.grpObjObj (F := Over.pullback u) (G := J.over) := by
  have : IsSFT ((Over.pullback u).obj J.over).hom :=
    inferInstanceAs (IsSFT (pullback.snd J.alg.π u))
  exact AGp.overGrp_fromCommOver _

private def pullbackAGpCart {S T : Scheme.{0}} (J : AGp T) (u : S ⟶ T) :
    AGp.Cart u (pullbackAGp J u) J := by
  let B := (Over.pullback u).obj J.over
  let D := pullbackAGp J u
  let a : SFT.Cart u D.alg J.alg := ⟨pullback.fst J.alg.π u, IsPullback.of_hasPullback _ _⟩
  refine ⟨a, AGp.cartAdditive_of_add ?_⟩
  let e := TauCeti.GroupScheme.baseChangePointMulEquiv u (Grp.mk J.over) (B ⊗ B)
  have he (f : B ⊗ B ⟶ B) : (e f).left = f.left ≫ a.hom := rfl
  let f := CartesianMonoidalCategory.fst B B
  let g := CartesianMonoidalCategory.snd B B
  have h := congrArg Over.Hom.left (map_mul e f g)
  change (e (f * g)).left = (e f * e g).left at h
  rw [he] at h
  change D.addHom.hom ≫ a.hom = (a.prod a).hom ≫ μ[J.over].left
  have hmul : D.addHom.hom = μ[B].left :=
    congrArg (fun t : GrpObj B ↦ t.toMonObj.mul.left) (pullbackAGp_group J u)
  rw [hmul, MonObj.mul_eq_mul]
  change (f * g).left ≫ a.hom = (a.prod a).hom ≫ μ[J.over].left
  refine h.trans ?_
  change (CartesianMonoidalCategory.lift (e f) (e g) ≫ μ[J.over]).left = _
  rw [Over.comp_left]
  congr 1
  apply pullback.hom_ext
  · change (CartesianMonoidalCategory.lift (e f) (e g)).left ≫
        (CartesianMonoidalCategory.fst J.over J.over).left =
      (a.prod a).hom ≫ (SFT.fst J.alg J.alg).hom
    rw [← Over.comp_left, lift_fst, he]
    exact (a.prod_fst a).symm
  · change (CartesianMonoidalCategory.lift (e f) (e g)).left ≫
        (CartesianMonoidalCategory.snd J.over J.over).left =
      (a.prod a).hom ≫ (SFT.snd J.alg J.alg).hom
    rw [← Over.comp_left, lift_snd, he]
    exact (a.prod_snd a).symm

/-- On a field fibre the bundle obtained from the two cartesian squares represents
the Picard functor for the actual pullback in the slice category. -/
theorem representsZero_pullback {S : Scheme.{0}} {k : Type} [Field k] {u : Sp k ⟶ S}
    {Z : SFT S} {s : SFT.base S ⟶ Z} {J : AGp S}
    {P : RelPic.Lines Z (RelPic.over J.alg)} (r : RelPic.RepresentsZero Z s J P)
    {Y : SchFT k} (c : SFT.Cart u Y Z) {y : PicCore.star k ⟶ Y}
    (hy : y.hom ≫ c.hom = u ≫ s.hom) :
    letI : IsSFT ((Over.pullback u).obj J.over).hom :=
      inferInstanceAs (IsSFT (pullback.snd J.alg.π u))
    PicCore.RepresentsZero Y y (AGp.fromCommOver ((Over.pullback u).obj J.over))
      (RelPic.baseLine c (J.alg.cart u) P) :=
  r.baseChange s c (pullbackAGpCart J u) hy

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}

/-- The generic fibre of the relative `Pic⁰` is the specified Jacobian as a group
scheme. The comparison uses the base change of the rigidifying section. -/
theorem exists_generic_iso_of_representsZero
    (𝒳 : X.NormalModel O) (𝒥X : X.AbelJacobiSystem) {s : SFT.base _ ⟶ 𝒳.toSFT}
    {𝒥 : AGp (Spec (.of O))} {P : RelPic.Lines 𝒳.toSFT (RelPic.over 𝒥.alg)}
    (r : RelPic.RepresentsZero 𝒳.toSFT s 𝒥 P) [IsProper 𝒥.alg.π] [Smooth 𝒥.alg.π]
    [GeometricallyConnected 𝒥.alg.π] :
    ∃ α : (genericFibre O).obj 𝒥.over ≅ (ofTC 𝒥X.J).sch, IsMonHom α.hom := by
  let u := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let Y := 𝒳.toSFT.baseChange u
  let D := pullbackAGp 𝒥 u
  let d := pullbackAGpCart 𝒥 u
  let q := JacobianExistence.sectionBaseChange s u
  have hq : q.hom ≫ (𝒳.toSFT.cart u).hom = u ≫ s.hom := pullback.lift_fst _ _ _
  have r' := r.baseChange s (𝒳.toSFT.cart u) d hq
  let eY : Over.mk Y.π ≅ X.toOver := 𝒳.generic
  let e := (Over.forget _).mapIso eY
  have hpb : IsPullback e.hom Y.π X.toOver.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w eY.hom).trans (Category.comp_id _).symm⟩
  have : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) hpb X.smooth
  have : IsProper Y.π := MorphismProperty.of_isPullback (P := @IsProper) hpb X.proper
  have : GeometricallyIntegral Y.π :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) hpb X.geometricallyIntegral
  have : GeometricallyConnected Y.π := ⟨fun _ _ a _ p q h ↦ by
    have := GeometricallyIrreducible.geometrically_irreducibleSpace a p q h
    infer_instance⟩
  have : IsIntegral Y.X := GeometricallyIntegral.isIntegral_of_subsingleton Y.π
  have hdim : topologicalKrullDim Y.X = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans X.dim_eq_one
  have hd (z : Y.X) : Y.π.rdim z = 1 := by
    have hz := (Y.π.rdim_eq_dim z).trans hdim
    exact_mod_cast hz
  have : Smooth D.alg.π := inferInstanceAs (Smooth (pullback.snd 𝒥.alg.π u))
  have : IsProper D.alg.π := inferInstanceAs (IsProper (pullback.snd 𝒥.alg.π u))
  have : GeometricallyConnected D.alg.π :=
    inferInstanceAs (GeometricallyConnected (pullback.snd 𝒥.alg.π u))
  have hD : D.AbVar := D.abVar_iff_of_field.mpr ⟨inferInstance,
    AGp.Good.geomIntegral ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨α, hα⟩ := X.exists_picZeroIso_of_iso 𝒥X Y hd eY hD r'
  change @IsMonHom _ _ _ D.over (ofTC 𝒥X.J).sch D.overGrp.toMonObj _ α.hom at hα
  rw [show D.overGrp = _ from pullbackAGp_group 𝒥 u] at hα
  exact ⟨α, hα⟩

end SectionConjecture.SmoothProjCurve.NormalModel
