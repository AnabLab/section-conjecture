import SectionConjecture.AbelianVarieties.GoodModelBaseChange
import SectionConjecture.PartI.GenericValuation

/-!
# Base change of good models and generic points

Let `𝒳` be a good model of a curve `X` over `O`, and `𝒳_W` its base change along `φ : k → Ω` with
`W ∩ k = O` (`SmoothProjCurve.GoodModel.baseChange`). Going from the generic fibre of `𝒳_W` to
`𝒳` is going from `X_Ω` to `X`, to the generic fibre of `𝒳` and on to `𝒳`.

* `SmoothProjCurve.GoodModel.baseChange_generic_inv_fst`: the generic isomorphism of `𝒳_W`,
  projected to `𝒳`;
* `SmoothProjCurve.GoodModel.genericPoint_toPadicComplexInt_fst`: the generic point of the base
  change to `𝒪_{ℂ_p}`, projected to `𝒳`;
* `SmoothProjCurve.GoodModel.genericPoint_hom`: the generic point lies over `Spec ℂ_p`;
* `SmoothProjCurve.GoodModel.toPadicComplexInt_genericPoint_comp`: base change to `𝒪_{ℂ_p}`
  respects generic points.

These were proved in `SplitResidueSteps.lean`; they are used there and for the reduction of
Abel–Jacobi values at the centres of places (`SpecialKummerReduction.lean`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti.AlgebraicGeometry

namespace SectionConjecture

namespace SmoothProjCurve.GoodModel

/-- The isomorphism `(Over.pullbackComp f g).hom : (f ≫ g)^* Y ≅ f^* g^* Y` commutes with the
projections to `Y`. -/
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

/-- The inverse of `Over.pullbackComp f g` commutes with the projections to `Y`. -/
private theorem pullbackComp_inv_fst {T U S : Scheme} (f : T ⟶ U) (g : U ⟶ S)
    (Y : Over S) :
    ((Over.pullbackComp f g).inv.app Y).left ≫ pullback.fst Y.hom (f ≫ g) =
      pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g := by
  rw [← pullbackComp_hom_fst_fst f g Y, ← Category.assoc, ← Over.comp_left]
  simp

/-- The identification `f^* Y = g^* Y` for `f = g` commutes with the projections to `Y`. -/
private theorem eqToHom_pullback_fst {T S : Scheme} {f g : T ⟶ S} (h : f = g) (Y : Over S) :
    (eqToHom (pullback_obj_congr h Y)).left ≫ pullback.fst Y.hom g = pullback.fst Y.hom f := by
  subst g
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

section Square

variable {S U T R : Scheme} (baseO : U ⟶ S) (baseF : T ⟶ U) (genF : T ⟶ R) (intF : R ⟶ S)
  (h : genF ≫ intF = baseF ≫ baseO) (Y : Over S) (Z : Over U)
  (e : (Over.pullback baseO).obj Y ≅ Z)

/-- The projection to `Y` of the isomorphism `squareIso`, followed by `u⁻¹`, the projection to
`Z`, `e⁻¹` and the projection to `Y`, is the projection of `genF^* intF^* Y` to `Y`. -/
private theorem square_projection {B : Over T} (u : (Over.pullback baseF).obj Z ≅ B) :
    (((Over.pullbackComp genF intF).inv.app Y).left ≫
      (eqToHom (pullback_obj_congr h Y)).left ≫
      ((Over.pullbackComp baseF baseO).hom.app Y).left ≫
      ((Over.pullback baseF).map e.hom).left ≫ u.hom.left) ≫
      u.inv.left ≫ pullback.fst Z.hom baseF ≫ e.inv.left ≫ pullback.fst Y.hom baseO =
    pullback.fst (pullback.snd Y.hom intF) genF ≫ pullback.fst Y.hom intF := by
  have hmap : ((Over.pullback baseF).map e.hom).left ≫ pullback.fst Z.hom baseF =
      pullback.fst (pullback.snd Y.hom baseO) baseF ≫ e.hom.left :=
    pullback.lift_fst _ _ _
  have hgen : e.hom.left ≫ e.inv.left = 𝟙 _ := congrArg CommaMorphism.left e.hom_inv_id
  have hu : u.hom.left ≫ u.inv.left = 𝟙 _ := congrArg CommaMorphism.left u.hom_inv_id
  have hcomp := pullbackComp_hom_fst_fst baseF baseO Y
  have hcongr := eqToHom_pullback_fst h Y
  have hinv := pullbackComp_inv_fst genF intF Y
  simp only [Category.assoc]
  rw [← Category.assoc u.hom.left u.inv.left, hu, Category.id_comp,
    ← Category.assoc ((Over.pullback baseF).map e.hom).left, hmap, Category.assoc,
    ← Category.assoc e.hom.left e.inv.left, hgen, Category.id_comp, hcomp, hcongr, hinv]

/-- The isomorphism `genF^* intF^* Y ≅ B` of a commutative square `genF ≫ intF = baseF ≫ baseO`,
through `baseF^* baseO^* Y`, `e : baseO^* Y ≅ Z` and `u : baseF^* Z ≅ B`. The generic isomorphism
of `GoodModel.baseChange` has this form. -/
private def squareIso {B : Over T} (u : (Over.pullback baseF).obj Z ≅ B) :
    (Over.pullback genF).obj ((Over.pullback intF).obj Y) ≅ B :=
  (((Over.pullbackComp genF intF).app Y).symm ≪≫ eqToIso (pullback_obj_congr h Y) ≪≫
    (Over.pullbackComp baseF baseO).app Y) ≪≫ (Over.pullback baseF).mapIso e ≪≫ u

/-- The underlying morphism of `squareIso`. -/
private theorem squareIso_hom_left {B : Over T} (u : (Over.pullback baseF).obj Z ≅ B) :
    (squareIso baseO baseF genF intF h Y Z e u).hom.left =
      ((Over.pullbackComp genF intF).inv.app Y).left ≫
        (eqToHom (pullback_obj_congr h Y)).left ≫
        ((Over.pullbackComp baseF baseO).hom.app Y).left ≫
        ((Over.pullback baseF).map e.hom).left ≫ u.hom.left :=
  rfl

end Square

variable {k Ω : Type} [Field k] [Field Ω] {X : SmoothProjCurve k} {O : ValuationSubring k}

/-- The generic isomorphism of the base change of a good model, on underlying schemes. -/
private theorem baseChange_generic_hom_left (𝒳 : X.GoodModel O) (φ : k →+* Ω)
    {W : ValuationSubring Ω} (hW : W.comap φ = O) (Y : SmoothProjCurve Ω)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj X.toOver ≅ Y.toOver) :
    (𝒳.baseChange φ hW Y e).generic.hom.left =
      ((Over.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap W Ω)))
        (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).inv.app 𝒳.sch).left ≫
      (eqToHom (pullback_obj_congr (spec_map_comp_comapRingHom φ hW) 𝒳.sch)).left ≫
      ((Over.pullbackComp (Spec.map (CommRingCat.ofHom φ))
        (Spec.map (CommRingCat.ofHom (algebraMap O k)))).hom.app 𝒳.sch).left ≫
      ((Over.pullback (Spec.map (CommRingCat.ofHom φ))).map 𝒳.generic.hom).left ≫ e.hom.left :=
  squareIso_hom_left _ _ _ _ (spec_map_comp_comapRingHom φ hW) 𝒳.sch X.toOver 𝒳.generic e

/-- **The generic isomorphism of the base change of a good model, projected to the model.** Let
`𝒳` be a good model of `X` over `O`, and `𝒳_W` its base change along `φ : k → Ω` with `W ∩ k = O`,
with generic fibre `Y ≅ X_Ω` (`e`). Going from `Y` to the generic fibre of `𝒳_W` and on to `𝒳` is
going from `Y` to `X_Ω`, on to `X`, to the generic fibre of `𝒳` and on to `𝒳`. -/
theorem baseChange_generic_inv_fst (𝒳 : X.GoodModel O) (φ : k →+* Ω)
    {W : ValuationSubring Ω} (hW : W.comap φ = O) (Y : SmoothProjCurve Ω)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj X.toOver ≅ Y.toOver) :
    (𝒳.baseChange φ hW Y e).generic.inv.left ≫
        pullback.fst _ (Spec.map (CommRingCat.ofHom (algebraMap W Ω))) ≫
          pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom φ hW))) =
      e.inv.left ≫ pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom φ)) ≫
        𝒳.generic.inv.left ≫
          pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O k))) := by
  have h1 := baseChange_generic_hom_left 𝒳 φ hW Y e
  have h2 := square_projection (Spec.map (CommRingCat.ofHom (algebraMap O k)))
    (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (algebraMap W Ω)))
    (Spec.map (CommRingCat.ofHom (comapRingHom φ hW))) (spec_map_comp_comapRingHom φ hW)
    𝒳.sch X.toOver 𝒳.generic e
  rw [← h1] at h2
  let Gl : ((genericFibre W).obj (𝒳.baseChange φ hW Y e).sch).left ≅ Y.toOver.left :=
    (Over.forget _).mapIso (𝒳.baseChange φ hW Y e).generic
  have h2' : Gl.hom ≫ (e.inv.left ≫ pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom φ)) ≫
      𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O k)))) =
      pullback.fst (𝒳.baseChange φ hW Y e).sch.hom
          (Spec.map (CommRingCat.ofHom (algebraMap W Ω))) ≫
        pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom φ hW))) := h2
  change Gl.inv ≫ _ = _
  rw [Iso.inv_comp_eq, h2']

section Padic

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {σ : K →+* ℂ_[p]}

/-- The generic point `Spec F → 𝒳_{𝒪_{ℂ_p}}` of the base change of a good model `𝒳` over
`𝒪_K = placeSubring p σ`, followed by the projection to `𝒳`, is `η : Spec F → Y` followed by
`Y ≅ X_{ℂ_p} → X ≅ 𝒳_K → 𝒳`. -/
theorem genericPoint_toPadicComplexInt_fst {X : SmoothProjCurve K}
    (𝒳 : X.GoodModel (placeSubring p σ)) (Y : SmoothProjCurve ℂ_[p])
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom σ))).obj X.toOver ≅ Y.toOver)
    {F : Type} [Field F] [Algebra ℂ_[p] F] (η : SAV.spec ℂ_[p] F ⟶ Y.toOver) :
    (𝒳.toPadicComplexInt Y e).genericPoint η ≫
        pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom σ rfl))) =
      η.left ≫ e.inv.left ≫ pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom σ)) ≫
        𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom
          (Spec.map (CommRingCat.ofHom (algebraMap (placeSubring p σ) K))) := by
  have h := baseChange_generic_inv_fst 𝒳 σ (W := PadicComplexInt p) rfl Y e
  rw [GoodModel.genericPoint]
  exact (Category.assoc _ _ _).trans (congrArg (η.left ≫ ·) ((Category.assoc _ _ _).trans h))

/-- The generic point `Spec F → 𝒳` of a good model over `𝒪_{ℂ_p}` lies over
`Spec F → Spec ℂ_p → Spec 𝒪_{ℂ_p}`. -/
theorem genericPoint_hom {X : SmoothProjCurve ℂ_[p]} (𝒳 : X.GoodModel (PadicComplexInt p))
    {F : Type} [Field F] [Algebra ℂ_[p] F] (η : SAV.spec ℂ_[p] F ⟶ X.toOver) :
    𝒳.genericPoint η ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ_[p] F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p])) := by
  have hw : 𝒳.generic.inv.left ≫ pullback.snd 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p]))) = X.toOver.hom :=
    Over.w 𝒳.generic.inv
  rw [GoodModel.genericPoint, Category.assoc, Category.assoc, pullback.condition,
    ← Category.assoc 𝒳.generic.inv.left, hw, ← Category.assoc, Over.w η]
  rfl

set_option maxHeartbeats 400000 in
/-- **Base change to `𝒪_{ℂ_p}` respects generic points.** Let `f : 𝒴 → 𝒳` be a morphism of good
models over `𝒪_K = placeSubring p σ` which is `g : Y → X` on generic fibres (`hfg`), and let `ηX`
and `ηY` be generic points of `X' ≅ X_{ℂ_p}` and `Y' ≅ Y_{ℂ_p}`, compatible with `g` and with
`F_X → F_Y` (`hη`). Then the base change of `f` to `𝒪_{ℂ_p}` is compatible with the generic points
of the base changes of `𝒴` and `𝒳`. This is the input `hπ` of D4 (`exists_residueCurves_pullback`)
for `𝒴_n → 𝒳`. -/
theorem toPadicComplexInt_genericPoint_comp {X Y : SmoothProjCurve K}
    (𝒳 : X.GoodModel (placeSubring p σ)) (𝒴 : Y.GoodModel (placeSubring p σ))
    (f : 𝒴.sch ⟶ 𝒳.sch) (g : Y.toOver ⟶ X.toOver)
    (hfg : (genericFibre _).map f ≫ 𝒳.generic.hom = 𝒴.generic.hom ≫ g)
    (X' Y' : SmoothProjCurve ℂ_[p])
    (eX : (Over.pullback (Spec.map (CommRingCat.ofHom σ))).obj X.toOver ≅ X'.toOver)
    (eY : (Over.pullback (Spec.map (CommRingCat.ofHom σ))).obj Y.toOver ≅ Y'.toOver)
    {FX FY : Type} [Field FX] [Field FY] [Algebra ℂ_[p] FX] [Algebra ℂ_[p] FY] [Algebra FX FY]
    [IsScalarTower ℂ_[p] FX FY] (ηX : SAV.spec ℂ_[p] FX ⟶ X'.toOver)
    (ηY : SAV.spec ℂ_[p] FY ⟶ Y'.toOver)
    (hη : ηY ≫ eY.inv ≫ (Over.pullback (Spec.map (CommRingCat.ofHom σ))).map g ≫ eX.hom =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FY) ≫ ηX) :
    (𝒴.toPadicComplexInt Y' eY).genericPoint ηY ≫
        ((Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom σ rfl)))).map f).left =
      Spec.map (CommRingCat.ofHom (algebraMap FX FY)) ≫
        (𝒳.toPadicComplexInt X' eX).genericPoint ηX := by
  apply pullback.hom_ext
  · have h1 : ((Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom σ rfl)))).map f).left ≫
        pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom σ rfl))) =
        pullback.fst 𝒴.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom σ rfl))) ≫ f.left :=
      pullback.lift_fst _ _ _
    have h2 : ((genericFibre (placeSubring p σ)).map f).left ≫ pullback.fst 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (algebraMap (placeSubring p σ) K))) =
        pullback.fst 𝒴.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap (placeSubring p σ) K))) ≫
          f.left :=
      pullback.lift_fst _ _ _
    have h3 : 𝒴.generic.inv.left ≫ ((genericFibre _).map f).left =
        g.left ≫ 𝒳.generic.inv.left := by
      have h : 𝒴.generic.inv ≫ (genericFibre _).map f = g ≫ 𝒳.generic.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← hfg, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      exact congrArg CommaMorphism.left h
    have h4 : ((Over.pullback (Spec.map (CommRingCat.ofHom σ))).map g).left ≫
        pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom σ)) =
        pullback.fst Y.toOver.hom (Spec.map (CommRingCat.ofHom σ)) ≫ g.left :=
      pullback.lift_fst _ _ _
    have h5 : ηY.left ≫ eY.inv.left ≫
        ((Over.pullback (Spec.map (CommRingCat.ofHom σ))).map g).left =
        Spec.map (CommRingCat.ofHom (algebraMap FX FY)) ≫ ηX.left ≫ eX.inv.left := by
      have h : ηY ≫ eY.inv ≫ (Over.pullback (Spec.map (CommRingCat.ofHom σ))).map g =
          SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FY) ≫ ηX ≫ eX.inv := by
        rw [← Category.assoc, ← Category.assoc, ← Iso.eq_comp_inv] at hη
        rw [← Category.assoc, hη, Category.assoc]
      exact congrArg CommaMorphism.left h
    have hY := genericPoint_toPadicComplexInt_fst 𝒴 Y' eY ηY
    have hX := genericPoint_toPadicComplexInt_fst 𝒳 X' eX ηX
    erw [Category.assoc, h1, ← Category.assoc, hY, Category.assoc, Category.assoc,
      Category.assoc (pullback.fst Y.toOver.hom (Spec.map (CommRingCat.ofHom σ))),
      Category.assoc 𝒴.generic.inv.left, ← h2, reassoc_of% h3, ← reassoc_of% h4,
      reassoc_of% h5, Category.assoc (Spec.map (CommRingCat.ofHom (algebraMap FX FY))), hX]
  · have h6 : ((Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom σ rfl)))).map f).left ≫
        pullback.snd 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom σ rfl))) =
        pullback.snd 𝒴.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom σ rfl))) :=
      pullback.lift_snd _ _ _
    erw [Category.assoc, h6, genericPoint_hom (𝒴.toPadicComplexInt Y' eY) ηY, Category.assoc,
      genericPoint_hom (𝒳.toPadicComplexInt X' eX) ηX]
    have hsc : Spec.map (CommRingCat.ofHom (algebraMap FX FY)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ_[p] FX)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ_[p] FY)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    rw [← Category.assoc (Spec.map (CommRingCat.ofHom (algebraMap FX FY))), hsc]

end Padic

end SmoothProjCurve.GoodModel

end SectionConjecture
