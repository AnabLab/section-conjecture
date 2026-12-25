import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.PartI.GoodModelClosed

/-!
# Comparing reductions after extending the ground field

For a good model over a valuation ring, take its base change to the valuation ring
of a field extension. Over a common valued overfield, a point belongs to the kernel
of reduction modulo an ideal exactly when its corresponding point does.

We first compare the generic-fibre projections in the pullback square. Uniqueness
in the valuative criterion then identifies the two integral extensions of a point.
The point equivalence for the base-changed model carries one reduction to the other.
This is used for division on the formal ball in draft §4, lines 229–247.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.SplitLocal

private theorem pullbackComp_hom_fst_fst {T U S : Scheme} (f : T ⟶ U) (g : U ⟶ S)
    (Y : Over S) :
    ((Over.pullbackComp f g).hom.app Y).left ≫
        pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g =
      pullback.fst Y.hom (f ≫ g) := by
  have h := conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ g))
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)) (Over.mapComp f g).inv Y
  rw [Adjunction.comp_counit_app] at h
  have hl := congrArg CommaMorphism.left h
  change ((Over.pullbackComp f g).hom.app Y).left ≫
      (pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g) =
    𝟙 _ ≫ pullback.fst Y.hom (f ≫ g) at hl
  simpa only [Category.id_comp] using hl

private theorem pullbackComp_inv_fst {T U S : Scheme} (f : T ⟶ U) (g : U ⟶ S)
    (Y : Over S) :
    ((Over.pullbackComp f g).inv.app Y).left ≫ pullback.fst Y.hom (f ≫ g) =
      pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g := by
  rw [← pullbackComp_hom_fst_fst f g Y, ← Category.assoc, ← Over.comp_left]
  simp

private theorem monPullbackCongr_hom_fst {T S : Scheme} {f g : T ⟶ S} (h : f = g)
    (Y : Over S) [MonObj Y] :
    ((SAVGoodModel.monPullbackCongr h (Mon.mk Y)).hom.hom).left ≫ pullback.fst Y.hom g =
      pullback.fst Y.hom f := by
  subst g
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

open SmoothProjCurve.GoodModel (comapRingHom spec_map_comp_comapRingHom)

section ModelComparison

variable {K F Ω : Type} [Field K] [Field F] [Field Ω] [Algebra K Ω] [Algebra F Ω]
  {O : ValuationSubring K} {V : ValuationSubring F} {W : ValuationSubring Ω}
  {A : SAV.AbVar K} {B : SAV.AbVar F} (𝒜 : A.GoodModel O) (ℬ : B.GoodModel V)
  (hA : W.comap (algebraMap K Ω) = O) (hB : W.comap (algebraMap F Ω) = V)
  (π : ℬ.sch.left ⟶ 𝒜.sch.left) (x : A.Point Ω) (y : B.Point Ω)

private abbrev integralLiftA :=
  (𝒜.integralPointEquiv hA).symm (𝒜.genericPoint x)

private abbrev integralLiftB :=
  (ℬ.integralPointEquiv hB).symm (ℬ.genericPoint y)

private theorem integralLift_comp_of_generic_comp
    (E : ℬ.PointOf (integralMap hB) ≃+ 𝒜.PointOf (integralMap hA))
    (hE : ∀ t, (Additive.toMul (E t)).left = (Additive.toMul t).left ≫ π)
    (hgeneric : (Additive.toMul y).left ≫ ℬ.genericInclusion ≫ π =
      (Additive.toMul x).left ≫ 𝒜.genericInclusion) :
    (Additive.toMul (integralLiftB ℬ hB y)).left ≫ π =
      (Additive.toMul (integralLiftA 𝒜 hA x)).left := by
  let tB := integralLiftB ℬ hB y
  let tA := integralLiftA 𝒜 hA x
  have ht : E tB = tA := by
    apply (𝒜.bijective_restrictGeneric hA).injective
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫ (Additive.toMul (E tB)).left =
      Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫ (Additive.toMul tA).left
    rw [hE, ← Category.assoc, ℬ.extend_spec hB y, 𝒜.extend_spec hA x, Category.assoc]
    exact hgeneric
  exact (hE tB).symm.trans (congrArg (fun t => (Additive.toMul t).left) ht)

private theorem reductionMod_zero_iff_of_integralLift_comp
    (I : Ideal W)
    (i : O →+* V) (hi : (integralMap hB).comp i = integralMap hA)
    (hE : ∀ (R : Type) [CommRing R] (b : V →+* R) (a : O →+* R), b.comp i = a →
      ∃ E : ℬ.PointOf b ≃+ 𝒜.PointOf a, ∀ t,
        (Additive.toMul (E t)).left = (Additive.toMul t).left ≫ π)
    (hLift : (Additive.toMul (integralLiftB ℬ hB y)).left ≫ π =
      (Additive.toMul (integralLiftA 𝒜 hA x)).left) :
    ℬ.reductionMod hB I y = 0 ↔ 𝒜.reductionMod hA I x = 0 := by
  let q := Ideal.Quotient.mk I
  have hc : (q.comp (integralMap hB)).comp i = q.comp (integralMap hA) :=
    (RingHom.comp_assoc _ _ _).trans (congrArg q.comp hi)
  obtain ⟨E, hE⟩ := hE _ _ _ hc
  have he : E (ℬ.reductionMod hB I y) = 𝒜.reductionMod hA I x := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    rw [hE]
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
        (Additive.toMul (integralLiftB ℬ hB y)).left) ≫ π =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
        (Additive.toMul (integralLiftA 𝒜 hA x)).left
    rw [Category.assoc, hLift]
  exact ⟨fun h => he.symm.trans ((congrArg E h).trans E.map_zero),
    fun h => E.injective (he.trans (h.trans E.map_zero.symm))⟩

end ModelComparison

section BaseChange

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {O : ValuationSubring k} {V : ValuationSubring F}
  {A : SAV.AbVar k} (𝒜 : A.GoodModel O) (hV : V.comap (algebraMap k F) = O)

private def baseChangeGoodModelAlong : (A.baseChange F).GoodModel V :=
  let e : (Over.pullback (AV.baseMap k F)).obj A.sch ≅ (A.baseChange F).sch := Iso.refl _
  have : IsMonHom e.hom := inferInstanceAs (IsMonHom (𝟙 (A.baseChange F).sch))
  SAVGoodModel.baseChange 𝒜 (algebraMap k F) hV _ e

private abbrev modelProjection :
    (baseChangeGoodModelAlong 𝒜 hV).sch.left ⟶ 𝒜.sch.left :=
  pullback.fst 𝒜.sch.hom (Spec.map (CommRingCat.ofHom
    (comapRingHom (algebraMap k F) hV)))

section PullbackProjection

variable {S U T R : Scheme} (baseO : U ⟶ S) (baseF : T ⟶ U) (genF : T ⟶ R) (intF : R ⟶ S)
  (h : genF ≫ intF = baseF ≫ baseO) (Y : Over S) [MonObj Y] (Z : Over U)
  (e : (Over.pullback baseO).obj Y ≅ Z)

private theorem pullbackSquareHom_projection {B : Over T}
    (u : (Over.pullback baseF).obj Z ≅ B) :
    (𝟙 _ ≫ ((Over.pullbackComp genF intF).inv.app Y).left ≫
      ((SAVGoodModel.monPullbackCongr h (Mon.mk Y)).hom.hom).left ≫
      ((Over.pullbackComp baseF baseO).hom.app Y).left ≫ 𝟙 _ ≫
      ((Over.pullback baseF).map e.hom).left ≫ u.hom.left) ≫
      u.inv.left ≫ pullback.fst Z.hom baseF ≫ e.inv.left ≫ pullback.fst Y.hom baseO =
    pullback.fst (pullback.snd Y.hom intF) genF ≫ pullback.fst Y.hom intF := by
  let genericHom : pullback Y.hom baseO ⟶ Z.left := e.hom.left
  let genericInv : Z.left ⟶ pullback Y.hom baseO := e.inv.left
  let firstModel := pullback.fst (pullback.snd Y.hom intF) genF
  let firstBase := pullback.fst Z.hom baseF
  let firstGeneric := pullback.fst (pullback.snd Y.hom baseO) baseF
  let compInv : pullback (pullback.snd Y.hom intF) genF ⟶ pullback Y.hom (genF ≫ intF) :=
    ((Over.pullbackComp genF intF).inv.app Y).left
  let compCongr : pullback Y.hom (genF ≫ intF) ⟶ pullback Y.hom (baseF ≫ baseO) :=
    ((SAVGoodModel.monPullbackCongr h (Mon.mk Y)).hom.hom).left
  let compHom : pullback Y.hom (baseF ≫ baseO) ⟶
      pullback (pullback.snd Y.hom baseO) baseF :=
    ((Over.pullbackComp baseF baseO).hom.app Y).left
  let genericMap : pullback (pullback.snd Y.hom baseO) baseF ⟶ pullback Z.hom baseF :=
    ((Over.pullback baseF).map e.hom).left
  have hmap : genericMap ≫ firstBase = firstGeneric ≫ genericHom :=
    pullback.lift_fst _ _ _
  have hgen : genericHom ≫ genericInv = 𝟙 _ :=
    congrArg CommaMorphism.left e.hom_inv_id
  have hcomp : compHom ≫ firstGeneric ≫ pullback.fst Y.hom baseO =
      pullback.fst Y.hom (baseF ≫ baseO) := pullbackComp_hom_fst_fst baseF baseO Y
  have hcongr : compCongr ≫ pullback.fst Y.hom (baseF ≫ baseO) =
      pullback.fst Y.hom (genF ≫ intF) := monPullbackCongr_hom_fst h Y
  have hinv : compInv ≫ pullback.fst Y.hom (genF ≫ intF) =
      firstModel ≫ pullback.fst Y.hom intF := pullbackComp_inv_fst genF intF Y
  have hu : u.hom.left ≫ u.inv.left = 𝟙 _ := congrArg CommaMorphism.left u.hom_inv_id
  change (𝟙 _ ≫ compInv ≫ compCongr ≫ compHom ≫ 𝟙 _ ≫ genericMap ≫ u.hom.left) ≫
    u.inv.left ≫ firstBase ≫ genericInv ≫ pullback.fst Y.hom baseO =
    firstModel ≫ pullback.fst Y.hom intF
  simp only [Category.assoc, Category.id_comp]
  rw [← Category.assoc u.hom.left u.inv.left, hu, Category.id_comp,
    ← Category.assoc genericMap firstBase, hmap, Category.assoc,
    ← Category.assoc genericHom genericInv, hgen, Category.id_comp, hcomp, hcongr, hinv]

variable [GrpObj Z] [IsMonHom e.hom]

set_option synthInstance.maxHeartbeats 65000 in
set_option maxHeartbeats 400000 in
-- Write the isomorphism of SAVGoodModel.genericMonIso for an abstract square.
-- This keeps computation of the underlying arrow independent of the chosen models.
private def squareIso (B : Over T) [GrpObj B] (u : (Over.pullback baseF).obj Z ≅ B)
    [IsMonHom u.hom] :
    (Over.pullback genF).mapMon.obj
      ((Over.pullback intF).mapMon.obj (Mon.mk Y)) ≅ Mon.mk B :=
  (Functor.mapMonCompIso.app (Mon.mk Y)).symm ≪≫
    (Functor.mapMonNatIso (Over.pullbackComp genF intF)).symm.app (Mon.mk Y) ≪≫
    SAVGoodModel.monPullbackCongr h (Mon.mk Y) ≪≫
    (Functor.mapMonNatIso (Over.pullbackComp baseF baseO)).app (Mon.mk Y) ≪≫
    (Functor.mapMonCompIso.app (Mon.mk Y)) ≪≫
    (Over.pullback baseF).mapMon.mapIso
      (Mon.mkIso' (M := (Over.pullback baseO).obj Y) (N := Z) e) ≪≫
    Mon.mkIso' u

set_option synthInstance.maxHeartbeats 65000 in
set_option maxHeartbeats 120000 in
private theorem underlying_pastedIsoTo (B : Over T) [GrpObj B]
    (u : (Over.pullback baseF).obj Z ≅ B) [IsMonHom u.hom] :
    (squareIso baseO baseF genF intF h Y Z e B u).hom.hom.left =
      𝟙 _ ≫ ((Over.pullbackComp genF intF).inv.app Y).left ≫
        ((SAVGoodModel.monPullbackCongr h (Mon.mk Y)).hom.hom).left ≫
        ((Over.pullbackComp baseF baseO).hom.app Y).left ≫ 𝟙 _ ≫
        ((Over.pullback baseF).map e.hom).left ≫ u.hom.left := by
  rfl

end PullbackProjection

set_option synthInstance.maxHeartbeats 65000 in
set_option maxHeartbeats 250000 in
private theorem genericMonHom_left_general
    (B : SAV.AbVar F) (u : (Over.pullback (AV.baseMap k F)).obj A.sch ≅ B.sch)
    [IsMonHom u.hom] :
    (SAVGoodModel.genericMonIso 𝒜 (algebraMap k F) hV B u).hom.hom.left =
      𝟙 _ ≫ ((Over.pullbackComp
        (Spec.map (CommRingCat.ofHom (algebraMap V F)))
        (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k F) hV)))).inv.app 𝒜.sch).left ≫
      ((SAVGoodModel.monPullbackCongr
        (spec_map_comp_comapRingHom (algebraMap k F) hV) (Mon.mk 𝒜.sch)).hom.hom).left ≫
      ((Over.pullbackComp (AV.baseMap k F)
        (Spec.map (CommRingCat.ofHom (algebraMap O k)))).hom.app 𝒜.sch).left ≫ 𝟙 _ ≫
      ((Over.pullback (AV.baseMap k F)).map 𝒜.generic.hom).left ≫ u.hom.left :=
  underlying_pastedIsoTo _ (AV.baseMap k F) _ _
    (spec_map_comp_comapRingHom (algebraMap k F) hV) 𝒜.sch A.sch 𝒜.generic B.sch u

set_option maxHeartbeats 75000 in
private theorem genericInclusion_comp_of_baseChange
    (B : SAV.AbVar F) (u : (Over.pullback (AV.baseMap k F)).obj A.sch ≅ B.sch)
    [IsMonHom u.hom] :
    (SAVGoodModel.baseChange 𝒜 (algebraMap k F) hV B u).genericInclusion ≫
        pullback.fst 𝒜.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k F) hV))) =
      u.inv.left ≫ pullback.fst A.sch.hom (AV.baseMap k F) ≫ 𝒜.genericInclusion := by
  let ℬ := SAVGoodModel.baseChange 𝒜 (algebraMap k F) hV B u
  let baseO := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let baseF := AV.baseMap k F
  let genF := Spec.map (CommRingCat.ofHom (algebraMap V F))
  let intF := Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k F) hV))
  let h := spec_map_comp_comapRingHom (algebraMap k F) hV
  let e : ((genericFibre V).obj ℬ.sch).left ≅ B.sch.left :=
    (Over.forget _).mapIso ℬ.generic
  let fstF : ((genericFibre V).obj ℬ.sch).left ⟶ ℬ.sch.left := pullback.fst ℬ.sch.hom genF
  let proj : ℬ.sch.left ⟶ 𝒜.sch.left := pullback.fst 𝒜.sch.hom intF
  let genericProjection : pullback A.sch.hom baseF ⟶ 𝒜.sch.left :=
    pullback.fst A.sch.hom baseF ≫ 𝒜.genericInclusion
  let u' : pullback A.sch.hom baseF ≅ B.sch.left := (Over.forget _).mapIso u
  have he : e.hom ≫ u'.inv ≫ genericProjection = fstF ≫ proj := by
    refine (congrArg (fun m => m ≫ u'.inv ≫ genericProjection)
      (genericMonHom_left_general 𝒜 hV B u)).trans ?_
    exact pullbackSquareHom_projection baseO baseF genF intF h 𝒜.sch A.sch 𝒜.generic u
  change (e.inv ≫ fstF) ≫ proj = u'.inv ≫ genericProjection
  rw [Category.assoc e.inv fstF proj, ← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]

set_option maxHeartbeats 100000 in
private theorem baseChangeGoodModel_genericInclusion :
    (baseChangeGoodModelAlong 𝒜 hV).genericInclusion ≫ modelProjection 𝒜 hV =
      pullback.fst A.sch.hom (AV.baseMap k F) ≫ 𝒜.genericInclusion := by
  let u : (Over.pullback (AV.baseMap k F)).obj A.sch ≅ (A.baseChange F).sch := Iso.refl _
  have : IsMonHom u.hom := inferInstanceAs (IsMonHom (𝟙 (A.baseChange F).sch))
  exact (genericInclusion_comp_of_baseChange 𝒜 hV _ u).trans (Category.id_comp _)

private def baseChangeModelPointEquiv {R : Type} [CommRing R] (g : V →+* R) :
    (baseChangeGoodModelAlong 𝒜 hV).PointOf g ≃+
      𝒜.PointOf (g.comp (comapRingHom (algebraMap k F) hV)) :=
  let e : (Over.pullback (AV.baseMap k F)).obj A.sch ≅ (A.baseChange F).sch := Iso.refl _
  have : IsMonHom e.hom := inferInstanceAs (IsMonHom (𝟙 (A.baseChange F).sch))
  SAVGoodModel.pointEquiv 𝒜 (algebraMap k F) hV _ e g

private theorem baseChangeModelPointEquiv_left {R : Type} [CommRing R]
    (g : V →+* R) (y : (baseChangeGoodModelAlong 𝒜 hV).PointOf g) :
    (Additive.toMul (baseChangeModelPointEquiv 𝒜 hV g y)).left =
      (Additive.toMul y).left ≫ modelProjection 𝒜 hV := by
  change 𝟙 _ ≫ ((Additive.toMul y).left ≫ modelProjection 𝒜 hV) = _
  exact Category.id_comp _

private def baseChangeModelPointEquivOver {R : Type} [CommRing R]
    (g : V →+* R)
    (f : O →+* R)
    (h : g.comp (comapRingHom (algebraMap k F) hV) = f) :
    (baseChangeGoodModelAlong 𝒜 hV).PointOf g ≃+ 𝒜.PointOf f := by
  subst f
  exact baseChangeModelPointEquiv 𝒜 hV g

private theorem baseChangeModelPointEquivOver_left {R : Type} [CommRing R]
    (g : V →+* R)
    (f : O →+* R)
    (h : g.comp (comapRingHom (algebraMap k F) hV) = f)
    (y : (baseChangeGoodModelAlong 𝒜 hV).PointOf g) :
    (Additive.toMul (baseChangeModelPointEquivOver 𝒜 hV g f h y)).left =
      (Additive.toMul y).left ≫ modelProjection 𝒜 hV := by
  subst f
  exact baseChangeModelPointEquiv_left 𝒜 hV g y

variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
  {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V)
  (hWO : W.comap (algebraMap k Ω) = O)

private theorem integralMaps_comp :
    (integralMap hW).comp (comapRingHom (algebraMap k F) hV) = integralMap hWO :=
  RingHom.ext fun a => Subtype.ext (IsScalarTower.algebraMap_apply k F Ω (a : k)).symm

set_option maxHeartbeats 400000 in
private theorem integralLift_baseChangeGoodModel_left (x : A.Point Ω) :
    (Additive.toMul (((baseChangeGoodModelAlong 𝒜 hV).integralPointEquiv
        (W := W) hW).symm
      ((baseChangeGoodModelAlong 𝒜 hV).genericPoint
        ((AV.baseChangePointEquiv (k := F) A Ω).symm x)))).left ≫ modelProjection 𝒜 hV =
      (Additive.toMul ((𝒜.integralPointEquiv hWO).symm
        (𝒜.genericPoint x))).left := by
  let ℬ := baseChangeGoodModelAlong 𝒜 hV
  let xL := (AV.baseChangePointEquiv (k := F) A Ω).symm x
  let g : V →+* W := integralMap hW
  let E := baseChangeModelPointEquivOver 𝒜 hV g (integralMap hWO)
    (integralMaps_comp hV hW hWO)
  refine integralLift_comp_of_generic_comp 𝒜 ℬ hWO hW (modelProjection 𝒜 hV) x xL E
    (baseChangeModelPointEquivOver_left 𝒜 hV g (integralMap hWO) _) ?_
  have hxL : (Additive.toMul xL).left ≫ pullback.fst A.sch.hom (AV.baseMap k F) =
      (Additive.toMul x).left :=
    (AV.baseChangePointEquiv_left A Ω xL).symm.trans
      (congrArg (fun y : A.Point Ω => (Additive.toMul y).left)
        ((AV.baseChangePointEquiv (k := F) A Ω).apply_symm_apply x))
  rw [baseChangeGoodModel_genericInclusion]
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun y => y ≫ 𝒜.genericInclusion) hxL)

set_option maxHeartbeats 400000 in
include hV in
/-- After base change to an extension field, the induced good model has the same
reduction kernels over any common valued overfield (draft §4, proof of (eq:splitnear)). -/
theorem exists_goodModel_baseChange_reductionMod_eq_zero_iff :
    ∃ ℬ : (A.baseChange F).GoodModel V, ∀ (I : Ideal W) (x : A.Point Ω),
      ℬ.reductionMod hW I ((AV.baseChangePointEquiv (k := F) A Ω).symm x) = 0 ↔
        𝒜.reductionMod hWO I x = 0 := by
  refine ⟨baseChangeGoodModelAlong 𝒜 hV, fun I x => ?_⟩
  exact reductionMod_zero_iff_of_integralLift_comp 𝒜 (baseChangeGoodModelAlong 𝒜 hV) hWO hW
    (modelProjection 𝒜 hV) x ((AV.baseChangePointEquiv (k := F) A Ω).symm x) I
    (comapRingHom (algebraMap k F) hV) (integralMaps_comp hV hW hWO)
    (fun R _ b a h => ⟨baseChangeModelPointEquivOver 𝒜 hV b a h,
      baseChangeModelPointEquivOver_left 𝒜 hV b a h⟩)
    (integralLift_baseChangeGoodModel_left 𝒜 hV hW hWO x)

end BaseChange

end SectionConjecture.SplitLocal
