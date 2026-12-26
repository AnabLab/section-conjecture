import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.PartI.SplitIsogeny
import SectionConjecture.PartI.SplitKummer
import SectionConjecture.PartI.SplitNear.EtaleTower
import SectionConjecture.PartI.EtaleGeneratorPullback
import SectionConjecture.PartI.SplitPullback
import SectionConjecture.PartI.FibreProductFunctionField
import SectionConjecture.Standard.CurveFunctionFieldBaseChange
import SectionConjecture.Standard.EtaleUnramified
import SectionConjecture.Standard.SpecialFibreGenus

/-!
# The steps of the residue valuations of `D_{χ,n}` (#2208)

The reduction of `SplitPieces.exists_residueValuations_of_isPullback` (`SplitResidueData.lean`,
steps (b), (b′), (c) of #1977) to D3 (`exists_residueCurves_kummer`), D4
(`exists_residueCurves_pullback`) and the following open steps (plan on #2208):
* the pieces of (b) in `SplitKummer.lean`: the Galois group of `D_χ → X`
  (`LocalCover.CoverQuotient.isGalois_functionField`) and the residue of a Kummer function of a
  selected row (`SplitPieces.pow_ne_residue_of_isSelected`);
* `SplitPieces.finrank_eq_of_isPullback`: the function fields of `D_{χ,n} = D_χ ×_X Y_n`;
* `SplitPieces.exists_etaleGenerator_of_isPullback`: D4's input `het`, étale generators from the
  finite étale cover `𝒴_n → 𝒳` over `𝒪_K`;
* `Standard.ramIndex_eq_one_of_etale` (`Standard/EtaleUnramified.lean`), for Riemann–Hurwitz.

Proved here:
* (b) `SplitPieces.exists_kummer_of_isSelected`, the Kummer function of a selected row, from the
  pieces in `SplitKummer.lean`;
* base change of good models to `𝒪_{ℂ_p}` respects generic points
  (`SmoothProjCurve.GoodModel.toPadicComplexInt_genericPoint_comp`);
* morphisms of curves and their function fields (`SmoothProjCurve.exists_algHom_of_surjective`,
  `SmoothProjCurve.exists_baseField`), and Riemann–Hurwitz for étale maps
  (`SmoothProjCurve.genus_sub_one_eq_of_etale`);
* (b′) `SplitPieces.exists_isDefinedOver_of_finite`, from D3.9 (`exists_isDefinedOver`);
* the good model of `Y_n` with its finite étale map to that of `X`
  (`SplitPieces.exists_goodModel_yQuotient`, from `exists_finiteEtaleCover`);
* the deck clause (`SplitPieces.exists_deck_algEquiv`,
  `SplitPieces.comap_eq_and_valuation_lt_one`);
* the assembly at one level `n` (`SplitPieces.exists_residueValuations_of_level`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture

/-! ### Base change of good models and generic points -/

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

/-! ### Morphisms of curves and their function fields -/

namespace SmoothProjCurve

variable {L : Type} [Field L]

/-- A surjective morphism `g : Y → Y'` of smooth projective curves induces a map `N' → N` of
their function fields, compatible with the generic points `η` and `η'`. -/
theorem exists_algHom_of_surjective {Y Y' : SmoothProjCurve L} (g : Y.toOver ⟶ Y'.toOver)
    [Surjective g.left] {N N' : Type} [Field N] [Field N'] [Algebra L N] [Algebra L N']
    (η : SAV.spec L N ⟶ Y.toOver) (hη : Flat η.left ∧ Mono η.left)
    (η' : SAV.spec L N' ⟶ Y'.toOver) (hη' : Flat η'.left ∧ Mono η'.left) :
    ∃ φ : N' →ₐ[L] N, η ≫ g = SAV.specMap φ ≫ η' := by
  obtain ⟨_, _⟩ := hη
  obtain ⟨_, _⟩ := hη'
  have : IsIntegral Y.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : IsIntegral Y'.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y'.toOver.hom
  obtain ⟨u₀, _, hu₀⟩ := exists_stalk_spec_map η.left
  obtain ⟨u', _, hu'⟩ := exists_stalk_spec_map η'.left
  -- `η ≫ g` factors through the generic point of `Y'`, since `g` is dominant
  have hfac : ∃ u : Y'.toOver.left.presheaf.stalk (g.left (genericPoint Y.toOver.left)) ⟶
      CommRingCat.of N,
      Spec.map u ≫ Y'.toOver.left.fromSpecStalk (g.left (genericPoint Y.toOver.left)) =
        η.left ≫ g.left :=
    ⟨g.left.stalkMap _ ≫ u₀, by
      rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
        ← Category.assoc, hu₀]⟩
  rw [g.left.apply_genericPoint] at hfac
  obtain ⟨u, hu⟩ := hfac
  obtain ⟨a, ha₀⟩ := Spec.map_surjective (Spec.map u ≫ inv (Spec.map u'))
  have ha : Spec.map a ≫ η'.left = η.left ≫ g.left := by
    rw [ha₀, ← hu', Category.assoc, IsIso.inv_hom_id_assoc, hu]
  have hb : CommRingCat.ofHom (algebraMap L N') ≫ a = CommRingCat.ofHom (algebraMap L N) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    have h₁ : η'.left ≫ Y'.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap L N')) :=
      Over.w η'
    have h₂ : g.left ≫ Y'.toOver.hom = Y.toOver.hom := Over.w g
    have h₃ : η.left ≫ Y.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap L N)) := Over.w η
    rw [← h₁, ← Category.assoc, ha, Category.assoc, h₂, h₃]
  let φ : N' →ₐ[L] N :=
    { a.hom with commutes' := fun t ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hb) t }
  exact ⟨φ, Over.OverMorphism.ext ha.symm⟩

/-- An isomorphism `g : Y ≅ Y'` of smooth projective curves induces an isomorphism `N' ≃ N` of
their function fields, compatible with the generic points `η` and `η'`. -/
theorem exists_algEquiv_of_iso {Y Y' : SmoothProjCurve L} (g : Y.toOver ≅ Y'.toOver)
    {N N' : Type} [Field N] [Field N'] [Algebra L N] [Algebra L N']
    (η : SAV.spec L N ⟶ Y.toOver) (hη : Flat η.left ∧ Mono η.left)
    (η' : SAV.spec L N' ⟶ Y'.toOver) (hη' : Flat η'.left ∧ Mono η'.left) :
    ∃ τ : N' ≃ₐ[L] N, η ≫ g.hom = SAV.specMap τ.toAlgHom ≫ η' := by
  have : IsIso g.hom.left := inferInstanceAs (IsIso ((Over.forget _).map g.hom))
  have : IsIso g.inv.left := inferInstanceAs (IsIso ((Over.forget _).map g.inv))
  obtain ⟨φ, hφ⟩ := exists_algHom_of_surjective g.hom η hη η' hη'
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_surjective g.inv η' hη' η hη
  have : Mono η := have := hη.2; Over.mono_of_mono_left η
  have : Mono η' := have := hη'.2; Over.mono_of_mono_left η'
  have h₁ : φ.comp ψ = AlgHom.id L N := by
    apply SAV.specMap_injective
    rw [SAV.specMap_id, ← cancel_mono η, SAV.specMap_comp, Category.assoc, ← hψ,
      ← Category.assoc, ← hφ, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have h₂ : ψ.comp φ = AlgHom.id L N' := by
    apply SAV.specMap_injective
    rw [SAV.specMap_id, ← cancel_mono η', SAV.specMap_comp, Category.assoc, ← hφ,
      ← Category.assoc, ← hψ, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  exact ⟨AlgEquiv.ofAlgHom φ ψ h₁ h₂, hφ⟩

end SmoothProjCurve

/-- Being a curve function field is invariant under isomorphism over the constants. A copy of
`IsCurveFunctionField.of_algEquiv` (`PartI/DescentPi1.lean`): importing that file here makes
instance search time out in `PartI/UniformTrace.lean`, which imports this one. -/
private theorem isCurveFunctionField_of_algEquiv {K F F' : Type} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (h : IsCurveFunctionField K F) (φ : F ≃ₐ[K] F') :
    IsCurveFunctionField K F' := by
  classical
  refine ⟨?_, φ.trdeg_eq.symm.trans h.trdeg_eq_one, fun x hx ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h.fg
    refine ⟨t.image φ, ?_⟩
    have : IntermediateField.adjoin K ((φ : F →ₐ[K] F') '' (t : Set F)) = ⊤ := by
      rw [← IntermediateField.adjoin_map, ht]
      exact eq_top_iff.mpr fun y _ ↦
        (IntermediateField.mem_map _).mpr ⟨φ.symm y, trivial, φ.apply_symm_apply y⟩
    rw [Finset.coe_image]
    exact this
  · obtain ⟨a, ha⟩ := h.algClosed (φ.symm x) (hx.algHom φ.symm.toAlgHom)
    exact ⟨a, by rw [← φ.commutes, ha, φ.apply_symm_apply]⟩

/-- **A function field over `K` inside one over `L`.** Let `C` be a curve over `K` and `F_D` a
function field of `C_L` over a field `L ⊇ K` (through the flat monomorphism `ηD`). Then `F_D`
contains a function field `F_K` of `C` over `K` which generates `F_D` over `L`, compatibly with the
generic points. From `SmoothProjCurve.exists_functionField_baseChange`. -/
theorem SmoothProjCurve.exists_baseField {K L : Type} [Field K] [CharZero K] [Field L]
    [CharZero L] [Algebra K L] (C : SmoothProjCurve K) {FD : Type} [Field FD] [Algebra L FD]
    [Algebra K FD] [IsScalarTower K L FD] (ηD : SAV.spec L FD ⟶ C.baseChange L)
    (hηD : Flat ηD.left ∧ Mono ηD.left) :
    ∃ (FK : Type) (_ : Field FK) (_ : Algebra K FK) (_ : Algebra FK FD)
      (_ : IsScalarTower K FK FD) (ηK : SAV.spec K FK ⟶ C.toOver),
      IsCurveFunctionField K FK ∧ IsCurveFunctionField L FD ∧
      IntermediateField.adjoin L (Set.range (algebraMap FK FD)) = ⊤ ∧
      (Flat ηK.left ∧ Mono ηK.left) ∧
      ηD.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap FK FD)) ≫ ηK.left := by
  obtain ⟨FK, _, _, F, _, _, _, ηK, ηL, hFK, hF, hcomm, hadj, hηK, hηL, hKL⟩ :=
    C.exists_functionField_baseChange L
  obtain ⟨τ, hτ⟩ := SmoothProjCurve.exists_algEquiv_of_iso (Y := C.baseChangeCurve L)
    (Y' := C.baseChangeCurve L) (Iso.refl _) ηD hηD ηL hηL
  let : Algebra FK FD := ((τ : F →+* FD).comp (algebraMap FK F)).toAlgebra
  have hsc : IsScalarTower K FK FD := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K FD c = τ (algebraMap FK F (algebraMap K FK c))
    rw [← RingHom.comp_apply (algebraMap FK F), hcomm, RingHom.comp_apply, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply K L FD]
  have hD : IsCurveFunctionField L FD := isCurveFunctionField_of_algEquiv hF τ
  refine ⟨FK, inferInstance, inferInstance, inferInstance, hsc, ηK, hFK, hD, ?_, hηK, ?_⟩
  · have hr : Set.range (algebraMap FK FD) =
        (τ : F →ₐ[L] FD) '' Set.range (algebraMap FK F) := by
      rw [← Set.range_comp]
      rfl
    rw [hr, ← IntermediateField.adjoin_map, hadj, ← AlgHom.fieldRange_eq_map,
      AlgEquiv.fieldRange_eq_top]
  · have e : (SAV.specMap τ.toAlgHom).left = Spec.map (CommRingCat.ofHom (τ : F →+* FD)) := rfl
    have h₁ : ηD.left = Spec.map (CommRingCat.ofHom (τ : F →+* FD)) ≫ ηL.left := by
      have := congrArg Over.Hom.left hτ
      rw [Iso.refl_hom, Category.comp_id, Over.comp_left, e] at this
      exact this
    rw [h₁, Category.assoc, hKL, ← Category.assoc, ← Spec.map_comp]
    rfl

/-- **Riemann–Hurwitz for a finite étale morphism** `g : Y → Y'` of smooth projective curves over
a field of characteristic `0`, with function fields `N ⊇ N'`: `g(N) − 1 = [N : N'] (g(N') − 1)`.
From the Riemann–Hurwitz formula (`WeilCurves.FunctionField.riemannHurwitz_charZero`) and
`Standard.ramIndex_eq_one_of_etale`. -/
theorem SmoothProjCurve.genus_sub_one_eq_of_etale {L : Type} [Field L] [CharZero L]
    {Y Y' : SmoothProjCurve L} (g : Y.toOver ⟶ Y'.toOver) [IsFinite g.left] [Etale g.left]
    {N N' : Type} [Field N] [Field N'] [Algebra L N] [Algebra L N'] [Algebra N' N]
    [IsScalarTower L N' N] [FiniteDimensional N' N] (hN : IsCurveFunctionField L N)
    (hN' : IsCurveFunctionField L N') (η : SAV.spec L N ⟶ Y.toOver)
    (hη : Flat η.left ∧ Mono η.left) (η' : SAV.spec L N' ⟶ Y'.toOver)
    (hη' : Flat η'.left ∧ Mono η'.left)
    (hg : η ≫ g = SAV.specMap (IsScalarTower.toAlgHom L N' N) ≫ η') :
    (TauCeti.genus L N : ℤ) - 1 = Module.finrank N' N * ((TauCeti.genus L N' : ℤ) - 1) := by
  have := hN.isFunctionField
  have := hN'.isFunctionField
  have : CharZero N' := charZero_of_injective_algebraMap (algebraMap L N').injective
  have h := WeilCurves.FunctionField.riemannHurwitz_charZero (k := L) (K := N') (L := N) ∅
    fun Q _ ↦ Standard.ramIndex_eq_one_of_etale g hN hN' η hη η' hη' hg Q
  rw [← genus_eq hN, ← genus_eq hN', Finset.sum_empty, add_zero] at h
  rw [← genus_eq_tauCeti, ← genus_eq_tauCeti]
  linarith

/-- The base change of a morphism `q` of schemes over `S'` along `s : T → S'` is a pullback
of `q`. -/
theorem isPullback_overPullback_map {S' T : Scheme.{0}} (s : T ⟶ S') {S Z : Over S'}
    (q : Z ⟶ S) :
    IsPullback (pullback.fst Z.hom s) ((Over.pullback s).map q).left q.left
      (pullback.fst S.hom s) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd S.hom s) (v₂₂ := S.hom) (h₃₁ := s) ?_ ?_
    (IsPullback.of_hasPullback S.hom s)
  · have h₁ : ((Over.pullback s).map q).left ≫ pullback.snd S.hom s = pullback.snd Z.hom s :=
      Over.w ((Over.pullback s).map q)
    have h₂ : q.left ≫ S.hom = Z.hom := Over.w q
    rw [h₁, h₂]
    exact IsPullback.of_hasPullback Z.hom s
  · simp only [Over.pullback_map_left, pullback.lift_fst]

/-- The map `C_N / H → X` of a quotient of a local cover is surjective. -/
theorem LocalCover.CoverQuotient.surjective_toCurve {K : Type} [Field K]
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {k : Type} [Field k] [Algebra K k]
    [CharZero k] {z : X.Point k} {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)}
    (q : CoverQuotient 𝒥 z Ω N H) (hN : 0 < N) : Surjective q.toCurve.left := by
  have hs : Surjective (q.π.left ≫ q.toCurve.left) := by
    rw [← Over.comp_left, q.π_toCurve]
    exact LocalCover.surjective_toCurve 𝒥 z hN
  exact Surjective.of_comp q.π.left _

/-! ### The steps -/

namespace SplitPieces

open LocalCover SplitLocal SplitIsog SmoothProjCurve CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **(b): the Kummer function of a selected row** (`splitlocal.tex` l.98–104, `metrodisks.tex`
l.28–47 and l.62–73). Setting of `exists_residueValuations_of_isPullback`: `χ₀` is a row of the
connected part `L` at level `b`, `χ'` an extension of `χ₀` to `J[p^b](ℂ_p)`, and `D_χ = C_b/ker χ'`
(`qχ`) its cyclic cover of `X`. Suppose that `χ₀` is the restriction of a selected row `χ` at some
level `n ≥ b` (`hsel`). Let `F_X` and `F_{D_χ}` be the function fields of `X` and `D_χ` over `ℂ_p`,
with `F_X → F_{D_χ}` given by `D_χ → X` (`hχX`), and `O_X` the valuation of the special fibre of
the good model of `X` (`hOX`).

Claim: `F_{D_χ} = F_X(u)` with `u^{p^b} = f` and `[F_{D_χ} : F_X] = p^b`, for some `f ∈ F_X` which
is a unit at `O_X`, whose divisor is divisible by `p^b`, and whose residue `f̄` is not a `p`-th
power. These are the hypotheses of D3 (`exists_residueCurves_kummer`).

Why: `χ₀` is nonzero modulo `p`, since `χ` is selected, so `χ'` is onto and `D_χ → X` is cyclic of
degree `p^b`. By Kummer theory over `ℂ_p` it is `u^{p^b} = f` with `div f = p^b D`, and a constant
factor makes `f` a unit at `O_X`. The row modulo `p` has nonzero special Kummer class, by the
definition of `W` (`splitlocal.tex` l.102–104). On the good model the cover is `u^{p^b} = a` for an
integral unit `a` whose special differential `dā/ā` is nonzero (`metrodisks.tex` l.40–45, l.62–73),
so `ā` is not a `p`-th power. Kummer theory gives `a = f^j c^{p^b}` with `j` prime to `p`, so
neither is `f̄`.

Proof: from `LocalCover.CoverQuotient.isGalois_functionField`,
`LocalCover.CoverQuotient.isFinite_etale_toCurve`, `ramificationIdx_eq_one_of_ramIndex_eq_one`,
`exists_principal_eq_smul_of_pow_eq`, `OverInt.exists_valuation_eq_algebraMap`,
`surjective_of_isSelected`, `pow_ne_residue_of_isSelected` (`SplitKummer.lean`) and
`Standard.ramIndex_eq_one_of_etale`.

Finiteness of `K/k` ensures that the inertia definition of `multTate` gives `L^⊥` (#2518). -/
theorem exists_kummer_of_isSelected (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {X : SmoothProjCurve K}
    {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {b : ℕ} (hb : 1 ≤ b)
    (hsplit : ∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ t : tate 𝒥 ℂ_[p] p,
      galoisTate 𝒥 p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p)))
    (χ₀ : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →+ ZMod (p ^ b))
    (χ' : Torsion 𝒥 ℂ_[p] (p ^ b) →+ ZMod (p ^ b))
    (hχ' : ∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
      χ' (torsionPoint 𝒥 p b x) = χ₀ x)
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) χ'.ker)
    (hsel : ∃ n, b ≤ n ∧ ∃ χ : Row 𝒢 (comap_padicComplexInt p) p b n,
      (∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
        χ ⟨(levelSubmodule 𝒥 z 𝒢 (comap_padicComplexInt p) p b n).mkQ x,
          Submodule.mem_map_of_mem x.2⟩ = χ₀ x) ∧
      RowCharacters.IsSelected (wSel 𝒢 (comap_padicComplexInt p) p b n
        (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
          (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)) χ)
    {FX : Type} [Field FX] [Algebra ℂ_[p] FX] (hFX : TauCeti.IsFunctionField ℂ_[p] FX)
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (OX : OverInt p FX)
    (hOX : GoodModel.IsSpecialFibreValuation
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX OX)
    {FDχ : Type} [Field FDχ] [Algebra ℂ_[p] FDχ] [Algebra FX FDχ] [IsScalarTower ℂ_[p] FX FDχ]
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left)
    (hχX : ηχ ≫ (baseChangeOver K ℂ_[p]).map (qχ.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FDχ) ≫ ηX) :
    ∃ f : FXˣ, ∃ hfX : OX.1.valuation f = 1,
      (∃ D : TauCeti.Divisor ℂ_[p] FX,
        TauCeti.Divisor.principal hFX f = ((p ^ b : ℕ) : ℤ) • D) ∧
      (∀ c : ResidueField OX.1,
        c ^ p ≠ residue OX.1 ⟨f, (OX.1.valuation_le_one_iff _).mp hfX.le⟩) ∧
      ∃ pb : PowerBasis FX FDχ, pb.gen ^ (p ^ b) = algebraMap FX FDχ f ∧ pb.dim = p ^ b := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hp : p.Prime := Fact.out
  have hpb : 0 < p ^ b := pow_pos hp.pos b
  -- `χ'` is onto, so `F_{D_χ}/F_X` is cyclic of degree `p^b`
  have hFD : TauCeti.IsFunctionField ℂ_[p] FDχ :=
    (qχ.curve.baseChangeCurve ℂ_[p]).isFunctionField_of_flat_mono ηχ hηχ
  obtain ⟨hfin, hgal, ⟨e⟩⟩ := qχ.isGalois_functionField hpb ηX hηX ηχ hηχ hχX
  let e' : (FDχ ≃ₐ[FX] FDχ) ≃* Multiplicative (ZMod (p ^ b)) :=
    e.trans (AddEquiv.toMultiplicative
      (QuotientAddGroup.quotientKerEquivOfSurjective χ' (surjective_of_isSelected hχ' hsel)))
  have : IsCyclic (FDχ ≃ₐ[FX] FDχ) := isCyclic_of_surjective e'.symm e'.symm.surjective
  have hdeg : Module.finrank FX FDχ = p ^ b := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e'.toEquiv]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  -- a Kummer generator `α`, with `α^{p^b} = f₀ ∈ F_X`, as `F_X ⊇ ℂ_p` has the roots of unity
  have hζ : (primitiveRoots (Module.finrank FX FDχ) FX).Nonempty := by
    rw [hdeg]
    have : NeZero ((p ^ b : ℕ) : ℂ_[p]) := ⟨by exact_mod_cast hpb.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ b)
    exact ⟨algebraMap ℂ_[p] FX ζ,
      (mem_primitiveRoots hpb).mpr (hζ.map_of_injective (algebraMap ℂ_[p] FX).injective)⟩
  obtain ⟨α, ⟨f₀, hf₀⟩, hαtop⟩ := exists_root_adjoin_eq_top_of_isCyclic FX FDχ hζ
  rw [hdeg] at hf₀
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [IntermediateField.adjoin_zero] at hαtop
    have h1 := congrArg (fun L : IntermediateField FX FDχ ↦ Module.finrank FX L) hαtop
    simp only [IntermediateField.finrank_bot, IntermediateField.finrank_top', hdeg] at h1
    exact (Nat.one_lt_pow (by omega) hp.one_lt).ne h1
  have hf₀0 : f₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, pow_eq_zero_iff hpb.ne'] at hf₀
    exact hα0 hf₀
  -- normalise: `f = f₀ / c` with `v(c) = v(f₀)` is a unit at `O_X`, with the root `α d`
  have hκ : TauCeti.IsFunctionField (κ p) (ResidueField OX.1) := by
    obtain ⟨ζ, hζ1, hζ2⟩ := hOX.exists_generic
    exact SmoothProjCurve.isFunctionField_of_flat_mono _ ζ ⟨hζ1, hζ2⟩
  obtain ⟨c, hc⟩ := OverInt.exists_valuation_eq_algebraMap OX.2 hFX.trdeg_eq_one hκ hf₀0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact hf₀0 hc
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hpb
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hpb.ne', eq_comm, inv_eq_zero] at hd
    exact hc0 hd
  set f : FX := f₀ * algebraMap ℂ_[p] FX c⁻¹ with hfdef
  have hf0 : f ≠ 0 := mul_ne_zero hf₀0 (by simpa using hc0)
  have hvf : OX.1.valuation f = 1 := by
    rw [hfdef, map_mul, hc, ← map_mul, ← map_mul, mul_inv_cancel₀ hc0, _root_.map_one,
      _root_.map_one]
  set u : FDχ := α * algebraMap ℂ_[p] FDχ d with hudef
  have hu : u ^ (p ^ b) = algebraMap FX FDχ f := by
    rw [hudef, mul_pow, ← map_pow, hd, ← hf₀, hfdef, map_mul,
      ← IsScalarTower.algebraMap_apply ℂ_[p] FX FDχ]
  have hutop : IntermediateField.adjoin FX {u} = ⊤ := by
    rw [eq_top_iff, ← hαtop, IntermediateField.adjoin_simple_le_iff]
    have hα : α = u * algebraMap FX FDχ (algebraMap ℂ_[p] FX d⁻¹) := by
      rw [hudef, ← IsScalarTower.algebraMap_apply ℂ_[p] FX FDχ, mul_assoc, ← map_mul,
        mul_inv_cancel₀ hd0, _root_.map_one, mul_one]
    rw [hα]
    exact mul_mem (IntermediateField.mem_adjoin_simple_self FX u)
      (IntermediateField.algebraMap_mem _ _)
  have hint : IsIntegral FX u := Algebra.IsIntegral.isIntegral u
  let pb : PowerBasis FX FDχ := PowerBasis.ofAdjoinEqTop hint
    ((IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mp hutop)
  have hpbu : pb.gen = u := PowerBasis.ofAdjoinEqTop_gen _ _
  have hpbdim : pb.dim = p ^ b := by rw [← pb.finrank, hdeg]
  -- `div f ∈ p^b Div(F_X)`, as `D_χ → X` is finite étale
  obtain ⟨_, _⟩ := qχ.isFinite_etale_toCurve hpb
  have : IsIso (curveSelfIso (X := X)).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (curveSelfIso (X := X)).hom))
  let gχ : (qχ.curve.baseChangeCurve ℂ_[p]).toOver ⟶ (X.baseChangeCurve ℂ_[p]).toOver :=
    (baseChangeOver K ℂ_[p]).map (qχ.toCurve ≫ (curveSelfIso (X := X)).hom)
  have : IsFinite gχ.left := by
    have : IsFinite (qχ.toCurve ≫ (curveSelfIso (X := X)).hom).left := by
      rw [Over.comp_left]; infer_instance
    exact MorphismProperty.of_isPullback (isPullback_overPullback_map _ _) this
  have : Etale gχ.left := by
    have : Etale (qχ.toCurve ≫ (curveSelfIso (X := X)).hom).left := by
      rw [Over.comp_left]; infer_instance
    exact MorphismProperty.of_isPullback (isPullback_overPullback_map _ _) this
  have hNX := KummerGenus.isCurveFunctionField hFX
  have hNχ := KummerGenus.isCurveFunctionField hFD
  have hram := Standard.ramIndex_eq_one_of_etale gχ hNχ hNX ηχ hηχ ηX hηX hχX
  have := hNX.isFunctionField
  have := hNχ.isFunctionField
  obtain ⟨D, hD⟩ := exists_principal_eq_smul_of_pow_eq hFX hFD
    (ramificationIdx_eq_one_of_ramIndex_eq_one hram) (f := Units.mk0 f hf0) hu
  refine ⟨Units.mk0 f hf0, hvf, ⟨D, hD⟩, ?_, pb, by rw [hpbu]; exact hu, hpbdim⟩
  exact pow_ne_residue_of_isSelected p K 𝒢 χ₀ χ' hχ' qχ hsel ηX hηX OX hOX ηχ hηχ hχX hvf pb
    (by rw [hpbu]; exact hu)

/-- **The function fields of `D_{χ,n} = D_χ ×_X Y_n`** (`splitlocal.tex` l.106–113). Let
`D_{χ,n}` be the fibre product of `Y_n → X` and `D_χ → X`, as curves over `K` (`hpb`), and let
`F_X`, `F_Y`, `F_{D_χ}` and `F` be the function fields of `X`, `Y_n`, `D_χ` and `D_{χ,n}` over
`ℂ_p`, with the maps given by the morphisms of the square (`hYX`, `hDY`, `hDχ`). Then `F_Y/F_X` is
finite, `F` is generated by `F_Y` over `F_{D_χ}`, and `[F : F_{D_χ}] = [F_Y : F_X]`. These are the
inputs `hFDn` and `hdeg` of D4 (`exists_residueCurves_pullback`).

Why: `Y_n → X` is finite étale, and so is its base change `D_{χ,n} → D_χ`, of the same degree. The
generic fibre of `D_{χ,n} → D_χ` is `Spec (F_{D_χ} ⊗_{F_X} F_Y)`, a localisation of the integral
curve `D_{χ,n}` that is finite over `F_{D_χ}`, so `F = F_{D_χ} ⊗_{F_X} F_Y`. The proof for any
fibre product of curves is in `PartI/FibreProductFunctionField.lean`; it only needs that the maps
to `X` are surjective, hence finite. -/
theorem finrank_eq_of_isPullback (K : IntermediateField k ℂ_[p])
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    {𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))} {b n : ℕ} (hn : b ≤ n)
    {Hχ : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ b))} {HD : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ n))}
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) Hχ) (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) HD)
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    (h₁ : HD.map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
      subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)
    (h₂ : HD.map (torsionMap 𝒥 (pow_mul_pow_sub p hn).symm) ≤ Hχ)
    (hpb : IsPullback (qD.map qY (mul_one (p ^ n)).symm h₁)
      (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) qY.toCurve qχ.toCurve)
    {FX FY FDχ F : Type} [Field FX] [Field FY] [Field FDχ] [Field F] [Algebra ℂ_[p] FX]
    [Algebra ℂ_[p] FY] [Algebra ℂ_[p] FDχ] [Algebra ℂ_[p] F] [Algebra FX FY] [Algebra FY F]
    [Algebra FDχ F] [IsScalarTower ℂ_[p] FX FY] [IsScalarTower ℂ_[p] FY F]
    [IsScalarTower ℂ_[p] FDχ F]
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (ηY : SAV.spec ℂ_[p] FY ⟶ qY.curve.baseChange ℂ_[p]) (hηY : Flat ηY.left ∧ Mono ηY.left)
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left)
    (ηΩ : SAV.spec ℂ_[p] F ⟶ qD.curve.baseChange ℂ_[p]) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
    (hYX : ηY ≫ (baseChangeOver K ℂ_[p]).map (qY.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FY) ≫ ηX)
    (hDY : ηΩ ≫ (baseChangeOver K ℂ_[p]).map (qD.map qY (mul_one (p ^ n)).symm h₁) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FY F) ≫ ηY)
    (hDχ : ηΩ ≫ (baseChangeOver K ℂ_[p]).map (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FDχ F) ≫ ηχ) :
    FiniteDimensional FX FY ∧ IntermediateField.adjoin FDχ (Set.range (algebraMap FY F)) = ⊤ ∧
      Module.finrank FDχ F = Module.finrank FX FY := by
  have hpos (m : ℕ) : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  -- the maps `Y_n → X` and `D_χ → X` over `ℂ_p` are surjective
  have hsurj {C : SmoothProjCurve K} (t : C.toOver ⟶ X.baseChange K) (ht : Surjective t.left) :
      Surjective ((baseChangeOver K ℂ_[p]).map (t ≫ (curveSelfIso (X := X)).hom)).left := by
    have : IsIso (curveSelfIso (X := X)).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (curveSelfIso (X := X)).hom))
    have : Surjective (t ≫ (curveSelfIso (X := X)).hom).left := by
      rw [Over.comp_left]
      infer_instance
    exact MorphismProperty.of_isPullback (isPullback_overPullback_map _ _) this
  have hsY := hsurj qY.toCurve (qY.surjective_toCurve (hpos n))
  have hsχ := hsurj qχ.toCurve (qχ.surjective_toCurve (hpos b))
  -- the map `F_X → F_{D_χ}`
  obtain ⟨φ, hφ⟩ := SmoothProjCurve.exists_algHom_of_surjective
    (Y := qχ.curve.baseChangeCurve ℂ_[p]) (Y' := X.baseChangeCurve ℂ_[p])
    ((baseChangeOver K ℂ_[p]).map (qχ.toCurve ≫ (curveSelfIso (X := X)).hom)) ηχ hηχ ηX hηX
  let : Algebra FX FDχ := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ_[p] FX FDχ := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  -- the square over `ℂ_p`
  have hpbX : IsPullback (qD.map qY (mul_one (p ^ n)).symm h₁)
      (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) (qY.toCurve ≫ (curveSelfIso (X := X)).hom)
      (qχ.toCurve ≫ (curveSelfIso (X := X)).hom) :=
    hpb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (curveSelfIso (X := X))
      (by simp) (by simp) (by simp) (by simp)
  have hpb' := (hpbX.map (baseChangeOver K ℂ_[p])).map (Over.forget _)
  exact FibreProductFunctionField.finrank_eq (X := X.baseChangeCurve ℂ_[p])
    (Y := qY.curve.baseChangeCurve ℂ_[p]) (D := qχ.curve.baseChangeCurve ℂ_[p])
    (Z := qD.curve.baseChangeCurve ℂ_[p]) hpb' hηX hηY hηχ hηΩ hYX hφ hDY hDχ

/-- **D4's input `het`: étale generators** (`splitlocal.tex` l.136–141: "Pull back the regular
model along the finite étale map `𝒴_n → 𝒳` over `E'`"; plan on #2208). Setting of
`finrank_eq_of_isPullback`, with `K ⊆ E ⊆ ℂ_p` finite over `k`, the function fields `F_{D_χ,K}`
and `F_K` of `D_χ` and `D_{χ,n}` over `K`, and `F_{D_χ,E} ⊆ F_{D_χ}` and `F_E ⊆ F` the ones over
`E`, generated by those over `K` and by `E` (`hFDE`, `hFE`). Let `w` be a type-II valuation of
`F_{D_χ}` which is defined over `E` with respect to `F_{D_χ,E}` (`hdef`). Then `F_E/F_{D_χ,E}` has
an étale generator at `w ∩ F_{D_χ,E}` (`EtaleGenerator`), which generates `F` over `F_{D_χ}`, of
degree `[F : F_{D_χ}]`.

Why: `exists_finiteEtaleCover` gives a finite étale `𝒴_n → 𝒳` over `𝒪_K` with generic fibre
`Y_n → X`. Its base change to `𝒪_E`, localised at the centre of `w ∩ F_{X,E}` on `𝒳_{𝒪_E}` and
pulled back to `A = w ∩ F_{D_χ,E}`, is a finite étale `A`-algebra `C` with
`C ⊗_A F_{D_χ,E} = F_E`, since `D_{χ,n} = D_χ ×_X Y_n`. The residue field of `A` generates `κ(w)`
(`hdef`), so it is infinite, and the finite étale algebra `C ⊗_A κ(A)` over it has a generator. A
lift `θ ∈ C` generates `C` (Nakayama), and its characteristic polynomial is monic with separable
reduction. Its degree `[F_E : F_{D_χ,E}] = [F : F_{D_χ}]` is the degree of `D_{χ,n} → D_χ`.

Proved here by pulling `𝒴_n → 𝒳` back along the extension `Spec A → 𝒳` of the generic point, over
`𝒪_K` instead of `𝒪_E`, with the lemmas of `PartI/EtaleGeneratorPullback.lean`. -/
theorem exists_etaleGenerator_of_isPullback (K : IntermediateField k ℂ_[p])
    [FiniteDimensional k K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    {𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))} {b n : ℕ} (hn : b ≤ n)
    {Hχ : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ b))} {HD : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ n))}
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) Hχ) (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) HD)
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    (h₁ : HD.map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
      subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)
    (h₂ : HD.map (torsionMap 𝒥 (pow_mul_pow_sub p hn).symm) ≤ Hχ)
    (hpb : IsPullback (qD.map qY (mul_one (p ^ n)).symm h₁)
      (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) qY.toCurve qχ.toCurve)
    {FKχ : Type} [Field FKχ] [Algebra K FKχ] (ηKχ : SAV.spec K FKχ ⟶ qχ.curve.toOver)
    (hηKχ : Flat ηKχ.left ∧ Mono ηKχ.left)
    {FDχ : Type} [Field FDχ] [Algebra ℂ_[p] FDχ] [Algebra FKχ FDχ] [IsScalarTower K FKχ FDχ]
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left)
    (hχK : ηχ.left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap FKχ FDχ)) ≫ ηKχ.left)
    {FK : Type} [Field FK] [Algebra K FK] (ηK : SAV.spec K FK ⟶ qD.curve.toOver)
    (hηK : Flat ηK.left ∧ Mono ηK.left)
    {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FK F] [IsScalarTower K FK F]
    (ηΩ : SAV.spec ℂ_[p] F ⟶ qD.curve.baseChange ℂ_[p]) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
    (hΩK : ηΩ.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap FK F)) ≫ ηK.left)
    [Algebra FDχ F] [IsScalarTower ℂ_[p] FDχ F]
    (hDχ : ηΩ ≫ (baseChangeOver K ℂ_[p]).map (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FDχ F) ≫ ηχ)
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] [Algebra K E]
    [IsScalarTower K E ℂ_[p]]
    {FDE : Type} [Field FDE] [Algebra E FDE] [Algebra FDE FDχ] [IsScalarTower E FDE FDχ]
    (hFDE : Set.range (algebraMap FDE FDχ) =
      (Subfield.closure (Set.range (algebraMap FKχ FDχ) ∪ Set.range (algebraMap E FDχ)) :
        Set FDχ))
    {FE : Type} [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F]
    (hFE : Set.range (algebraMap FE F) =
      (Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F)) : Set F))
    [Algebra FDE FE] [Algebra FDE F] [IsScalarTower FDE FE F] [IsScalarTower FDE FDχ F]
    (w : OverInt p FDχ) (hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1))
    (hdef : Standard.IsDefinedOver E FDE w.1 w.2) :
    ∃ d : EtaleGenerator (w.1.comap (algebraMap FDE FDχ)) FE,
      IntermediateField.adjoin FDχ {algebraMap FE F d.pb.gen} = ⊤ ∧
      Module.finrank FDχ F = d.pb.dim := by
  -- the finite morphism `D_{χ,n} → D_χ` over `K`, and its generic fibre `Spec F_K`
  set r := qD.map qχ (pow_mul_pow_sub p hn).symm h₂
  have hpbL : IsPullback (qD.map qY (mul_one (p ^ n)).symm h₁).left r.left qY.toCurve.left
      qχ.toCurve.left := hpb.map (Over.forget _)
  have hsY := qY.surjective_toCurve (pow_pos (Fact.out : p.Prime).pos n)
  have hsr : Surjective r.left := MorphismProperty.of_isPullback hpbL hsY
  have hfr : IsFinite r.left := FibreProductFunctionField.isFinite_of_surjective r
  obtain ⟨φ, hφ⟩ := SmoothProjCurve.exists_algHom_of_surjective r ηK hηK ηKχ hηKχ
  let : Algebra FKχ FK := φ.toRingHom.toAlgebra
  have : IsScalarTower K FKχ FK := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have hgenK := Standard.isPullback_generic_of_isFinite qχ.curve qD.curve ηKχ hηKχ ηK hηK r hφ
  have : Module.Finite FKχ FK := by
    have h : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap FKχ FK))) :=
      MorphismProperty.of_isPullback hgenK hfr
    rw [IsFinite.SpecMap_iff] at h
    exact RingHom.finite_algebraMap.mp h
  -- the generic fibre over `ℂ_p`: `Spec F = Spec F_{D_χ} ×_{D_χ} D_{χ,n}`
  have hbc := isPullback_overPullback_map
    (Spec.map (CommRingCat.ofHom (algebraMap K ℂ_[p]))) r
  have : IsFinite ((baseChangeOver K ℂ_[p]).map r).left := MorphismProperty.of_isPullback hbc hfr
  have hgenC := (Standard.isPullback_generic_of_isFinite (qχ.curve.baseChangeCurve ℂ_[p])
    (qD.curve.baseChangeCurve ℂ_[p]) ηχ hηχ ηΩ hηΩ ((baseChangeOver K ℂ_[p]).map r)
    hDχ).paste_horiz hbc
  rw [hΩK, hχK] at hgenC
  have hφ' : ηK.left ≫ r.left = Spec.map (CommRingCat.ofHom (algebraMap FKχ FK)) ≫ ηKχ.left :=
    congr($(hφ).left)
  -- hence `F = F_{D_χ} ⊗_{F_{D_χ,K}} F_K`
  have hw₁ : CommRingCat.ofHom (algebraMap FKχ FK) ≫ CommRingCat.ofHom (algebraMap FK F) =
      CommRingCat.ofHom (algebraMap FKχ FDχ) ≫ CommRingCat.ofHom (algebraMap FDχ F) := by
    have := hηKχ.2
    refine Spec.map_injective ?_
    rw [Spec.map_comp, Spec.map_comp, ← cancel_mono ηKχ.left, Category.assoc, ← hφ',
      ← Category.assoc, hgenC.w, Category.assoc]
  let : Algebra FKχ F := ((algebraMap FDχ F).comp (algebraMap FKχ FDχ)).toAlgebra
  have : IsScalarTower FKχ FDχ F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower FKχ FK F := .of_algebraMap_eq fun x ↦
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hw₁) x).symm
  have hpC : Algebra.IsPushout FKχ FDχ FK F := by
    have hsq := IsPullback.of_right hgenC (by rw [← Spec.map_comp, ← Spec.map_comp, hw₁]) hgenK
    rw [← CommRingCat.isPushout_iff_isPushout]
    exact (IsPullback.of_map Scheme.Spec (congrArg Quiver.Hom.op hw₁) hsq).unop
  -- the maps `F_{D_χ,K} → F_{D_χ,E}` and `F_K → F_E`
  obtain ⟨ψ, hψ⟩ := EtaleGeneratorPullback.exists_ringHom_comp_eq (algebraMap FKχ FDχ)
    (algebraMap FDE FDχ) fun a ↦ hFDE ▸ Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  obtain ⟨ψ', hψ'⟩ := EtaleGeneratorPullback.exists_ringHom_comp_eq (algebraMap FK F)
    (algebraMap FE F) fun a ↦ hFE ▸ Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  let : Algebra FKχ FDE := ψ.toAlgebra
  let : Algebra FK FE := ψ'.toAlgebra
  let : Algebra FKχ FE := ((algebraMap FDE FE).comp ψ).toAlgebra
  have : IsScalarTower FKχ FDE FDχ := .of_algebraMap_eq fun x ↦ (DFunLike.congr_fun hψ x).symm
  have : IsScalarTower FK FE F := .of_algebraMap_eq fun x ↦ (DFunLike.congr_fun hψ' x).symm
  have : IsScalarTower FKχ FDE FE := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower FKχ FK FE := .of_algebraMap_eq fun x ↦ (algebraMap FE F).injective (by
    change algebraMap FE F (algebraMap FDE FE (algebraMap FKχ FDE x)) = _
    rw [← IsScalarTower.algebraMap_apply FDE FE F, IsScalarTower.algebraMap_apply FDE FDχ F,
      ← IsScalarTower.algebraMap_apply FKχ FDE FDχ, ← IsScalarTower.algebraMap_apply FK FE F,
      ← IsScalarTower.algebraMap_apply FKχ FK F, ← IsScalarTower.algebraMap_apply FKχ FDχ F])
  -- `F_E = F_{D_χ,E} ⊗_{F_{D_χ,K}} F_K`
  have hpE : Algebra.IsPushout FKχ FDE FK FE := by
    refine EtaleGeneratorPullback.isPushout_of_isPushout (L := FDχ) (M := F) ?_
    rw [hFE]
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
    · refine Subfield.subset_closure (Or.inl ⟨algebraMap E FDE c, ?_⟩)
      rw [IsScalarTower.algebraMap_apply FDE FDχ F, ← IsScalarTower.algebraMap_apply E FDE FDχ]
      exact (IsScalarTower.algebraMap_apply ℂ_[p] FDχ F c).symm
  -- so `Spec F_E = Spec F_{D_χ,E} ×_𝒳 𝒴_n` for the finite étale `𝒴_n → 𝒳` over `𝒪_K`
  obtain ⟨𝒴, f, v, x, hf, hfe, hcov, hx⟩ :=
    EtaleGeneratorPullback.exists_cover_isPullback p K 𝒥 z 𝒢 qY
  have hsqE := (((isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_iff_isPushout.mpr hpE)).flip.paste_horiz hgenK).paste_horiz
      hpbL).paste_horiz hcov
  -- the generic point of `D_χ` extends to `Spec A → 𝒳`, for `A = w ∩ F_{D_χ,E}`
  let A := w.1.comap (algebraMap FDE FDχ)
  have hA (c : placeSubring p (algebraMap K ℂ_[p])) :
      algebraMap FKχ FDE (algebraMap K FKχ c) ∈ A := by
    change algebraMap FDE FDχ _ ∈ w.1
    rw [← IsScalarTower.algebraMap_apply FKχ FDE FDχ, ← IsScalarTower.algebraMap_apply K FKχ FDχ]
    have hc : algebraMap K ℂ_[p] c ∈ w.1.comap (algebraMap ℂ_[p] FDχ) := by
      rw [w.2]
      exact c.2
    exact hc
  let φA : placeSubring p (algebraMap K ℂ_[p]) →+* A :=
    (((algebraMap FKχ FDE).comp (algebraMap K FKχ)).comp (algebraMap _ K)).codRestrict
      A.toSubring hA
  obtain ⟨l, hl⟩ := EtaleGeneratorPullback.exists_extends_of_isProper A φA 𝒢.curve.sch.hom
    (((Spec.map (CommRingCat.ofHom (algebraMap FKχ FDE)) ≫ ηKχ.left) ≫ qχ.toCurve.left) ≫ x) (by
      have h₁ : qχ.toCurve.left ≫ (X.baseChange K).hom = qχ.curve.toOver.hom := Over.w _
      have h₂ : ηKχ.left ≫ qχ.curve.toOver.hom =
        Spec.map (CommRingCat.ofHom (algebraMap K FKχ)) := Over.w ηKχ
      simp only [Category.assoc]
      rw [hx, reassoc_of% h₁, reassoc_of% h₂, ← Spec.map_comp, ← Spec.map_comp]
      rfl)
  have := EtaleGeneratorPullback.infinite_residueField_comap w hw hdef
  rw [← hl] at hsqE
  obtain ⟨d⟩ := EtaleGeneratorPullback.exists_etaleGenerator_of_isPullback_spec A f l _ hsqE
  exact ⟨d, EtaleGeneratorPullback.adjoin_eq_top_and_finrank_eq (k := FKχ) (K₁ := FK) d.pb⟩

/-- The norms in `ℂ_p` of the nonzero elements of `ℚ_p` are powers of `p`: the hypothesis `hk` of
D3.9 (`exists_isDefinedOver`) for `k = ℚ_p`. -/
private theorem norm_algebraMap_eq_zpow :
    ∀ x : ℚ_[p], x ≠ 0 → ∃ m : ℤ, ‖algebraMap ℚ_[p] ℂ_[p] x‖ = (p : ℝ) ^ m :=
  fun x hx ↦ ⟨-x.valuation, by
    rw [← Padic.norm_eq_zpow_neg_valuation hx, ← PadicComplex.norm_extends' p x]
    rfl⟩

omit [CharZero k] in
/-- **(b′): the valuations are defined over one finite `E₀`** (step (b′) of #1977;
`splitlocal.tex` l.115–117, "a common finite extension `E'/k` defining the fixed cyclic data").
Let `F` be the function field over `ℂ_p` of a curve over `K`, generated by its function field `F_K`
over `K`, and `s` a finite set of type-II valuations of `F`. There is a finite `E₀ ⊆ ℂ_p` over `k`
such that every `w ∈ s` is defined over every finite `E ⊇ E₀` (`Standard.IsDefinedOver`). This is
D3.9 (`exists_isDefinedOver`) over `ℚ_p`. -/
theorem exists_isDefinedOver_of_finite (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {FK : Type} [Field FK] [Algebra K FK] (hFK : IsCurveFunctionField K FK)
    {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FK F] [IsScalarTower K FK F]
    (hF : IsCurveFunctionField ℂ_[p] F)
    (hgen : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FK F)) = ⊤)
    (s : Finset (OverInt p F)) (hs : ∀ w ∈ s, TauCeti.IsFunctionField (κ p) (ResidueField w.1)) :
    ∃ E₀ : IntermediateField k ℂ_[p], FiniteDimensional k E₀ ∧
      ∀ E : IntermediateField k ℂ_[p], FiniteDimensional k E → E₀ ≤ E →
        ∀ (FE : Type) [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F],
          Set.range (algebraMap FE F) =
            (Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F)) :
              Set F) →
          ∀ w ∈ s, Standard.IsDefinedOver E FE w.1 w.2 := by
  classical
  have hK : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  have : FiniteDimensional ℚ_[p] (K.restrictScalars ℚ_[p]) := hK
  let : Algebra (K.restrictScalars ℚ_[p]) FK := (inferInstance : Algebra K FK)
  have : IsScalarTower (K.restrictScalars ℚ_[p]) FK F := IsScalarTower.of_algebraMap_eq fun c ↦
    IsScalarTower.algebraMap_apply K FK F c
  obtain ⟨E', hE', -, hE'def⟩ :=
    exists_isDefinedOver p (norm_algebraMap_eq_zpow p) (K.restrictScalars ℚ_[p]) hFK hF hgen s hs
  have : Module.Free ℚ_[p] E' := Module.Free.of_divisionRing ℚ_[p] E'
  let b := Module.finBasis ℚ_[p] E'
  let E₀ : IntermediateField k ℂ_[p] :=
    IntermediateField.adjoin k (Set.range fun i ↦ (b i : ℂ_[p]))
  have hE₀ : FiniteDimensional k E₀ := IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
    obtain ⟨i, rfl⟩ := hx
    exact ((IsIntegral.of_finite ℚ_[p] (b i)).map E'.val).tower_top
  have hE'E₀ : ∀ x ∈ E', x ∈ E₀ := by
    intro x hx
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : ℂ_[p]) := by
      have h := congrArg (fun y : E' ↦ (y : ℂ_[p])) (b.sum_repr ⟨x, hx⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_smul] at h
      exact h.symm
    rw [hx']
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ_[p] k ℂ_[p]]
    exact mul_mem (IntermediateField.algebraMap_mem E₀ _)
      (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  refine ⟨E₀, hE₀, fun E hE hE₀E FE _ _ _ _ hFE w hw ↦ ?_⟩
  have hEQ : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have hE'' : FiniteDimensional ℚ_[p] (E.restrictScalars ℚ_[p]) := hEQ
  let : Algebra (E.restrictScalars ℚ_[p]) FE := (inferInstance : Algebra E FE)
  have : IsScalarTower (E.restrictScalars ℚ_[p]) FE F := IsScalarTower.of_algebraMap_eq fun c ↦
    IsScalarTower.algebraMap_apply E FE F c
  exact hE'def (E.restrictScalars ℚ_[p]) hE'' (fun x hx ↦ hE₀E (hE'E₀ x hx)) FE hFE w hw

omit [CharZero k] in
/-- **The good model of `Y_n` over `𝒪_{ℂ_p}`** (`splitlocal.tex` l.23–28: "a finite étale cover
`𝒴_n → 𝒳` with generic fibre `Y_n → X`"). `Y_n → X` is finite étale, and there are a good model
`𝒴` of `Y_n` over `𝒪_{ℂ_p}` and a finite étale `π : 𝒴 → 𝒳` to the good model of `X`, compatible
with the generic points `ηY`, `ηX` (`hπ` of D4, `exists_residueCurves_pullback`): the base change
of the cover over `𝒪_K` of `exists_finiteEtaleCover`. -/
theorem exists_goodModel_yQuotient (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) {n : ℕ}
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    {FX FY : Type} [Field FX] [Field FY] [Algebra ℂ_[p] FX] [Algebra ℂ_[p] FY] [Algebra FX FY]
    [IsScalarTower ℂ_[p] FX FY] (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p])
    (ηY : SAV.spec ℂ_[p] FY ⟶ qY.curve.baseChange ℂ_[p])
    (hYX : ηY ≫ (baseChangeOver K ℂ_[p]).map (qY.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FY) ≫ ηX) :
    IsFinite qY.toCurve.left ∧ Etale qY.toCurve.left ∧
    ∃ (𝒴 : (qY.curve.baseChangeCurve ℂ_[p]).GoodModel (PadicComplexInt p))
      (π : 𝒴.sch ⟶ (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).sch),
      IsFinite π.left ∧ Etale π.left ∧
      𝒴.genericPoint ηY ≫ π.left = Spec.map (CommRingCat.ofHom (algebraMap FX FY)) ≫
        (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).genericPoint ηX := by
  have : IsScalarTower ℚ_[p] K ℂ_[p] := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  obtain ⟨𝒴, f, q, eY, hf, hfe, -, -, -, hqf, hqY⟩ := exists_finiteEtaleCover p 𝒥 z 𝒢 qY
  have ha : eY.inv ≫ (genericFibre _).map f ≫ 𝒢.curveGeneric.hom = qY.toCurve := by
    apply qY.hom_ext
    rw [qY.π_toCurve, ← hqY]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, hqf, ← 𝒢.torsorGenericIso_hom_toCurve,
      Iso.inv_hom_id_assoc]
  have hgen : IsFinite ((genericFibre _).map f).left ∧ Etale ((genericFibre _).map f).left :=
    ⟨MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_overPullback_map _ f) hf,
      MorphismProperty.of_isPullback (P := @Etale) (isPullback_overPullback_map _ f) hfe⟩
  have : IsIso eY.inv.left := inferInstanceAs (IsIso ((Over.forget _).map eY.inv))
  have : IsIso 𝒢.curveGeneric.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map 𝒢.curveGeneric.hom))
  have := hgen.1
  have := hgen.2
  have := hf
  have := hfe
  have hfg : (genericFibre _).map f ≫ 𝒢.curve.generic.hom =
      (𝒢.goodModelOfEtale f eY).generic.hom ≫ (qY.toCurve ≫ (curveSelfIso (X := X)).hom) := by
    change _ = eY.hom ≫ _
    rw [← ha]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, GoodModels.curveGeneric, Iso.trans_hom,
      Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  refine ⟨?_, ?_, (𝒢.goodModelOfEtale f eY).toPadicComplexInt (qY.curve.baseChangeCurve ℂ_[p])
    (Iso.refl _), (Over.pullback (Spec.map (CommRingCat.ofHom
      (GoodModel.comapRingHom (algebraMap K ℂ_[p]) rfl)))).map f, ?_, ?_, ?_⟩
  · rw [← ha, Over.comp_left, Over.comp_left]
    infer_instance
  · rw [← ha, Over.comp_left, Over.comp_left]
    infer_instance
  · exact MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_overPullback_map _ f) hf
  · exact MorphismProperty.of_isPullback (P := @Etale) (isPullback_overPullback_map _ f) hfe
  · have hη : ηY ≫ (Iso.refl _).inv ≫ (Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap K ℂ_[p])))).map (qY.toCurve ≫ (curveSelfIso (X := X)).hom) ≫
          (Iso.refl _).hom = SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FY) ≫ ηX := by
      rw [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact hYX
    have key := GoodModel.toPadicComplexInt_genericPoint_comp (σ := algebraMap K ℂ_[p])
      𝒢.curve (𝒢.goodModelOfEtale f eY) f (qY.toCurve ≫ (curveSelfIso (X := X)).hom) hfg
      (X.baseChangeCurve ℂ_[p]) (qY.curve.baseChangeCurve ℂ_[p]) (Iso.refl _) (Iso.refl _)
      ηX ηY hη
    exact key

omit [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- **The deck translations act on `F` over `F_Y`** (the deck clause of #2208, first half). A
translation by `t ∈ L_n` acts on the function field `F` of `D_{χ,n}` over `ℂ_p` by an automorphism
`τ`, compatible with the generic point, which fixes `F_Y` since `D_{χ,n} → Y_n` is invariant
under `L_n`. -/
theorem exists_deck_algEquiv (K : IntermediateField k ℂ_[p]) {X : SmoothProjCurve K}
    {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    {𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))} {n : ℕ}
    {HD : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ n))} (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) HD)
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    (h₁ : HD.map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
      subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)
    {FY F : Type} [Field FY] [Field F] [Algebra ℂ_[p] FY] [Algebra ℂ_[p] F] [Algebra FY F]
    [IsScalarTower ℂ_[p] FY F]
    (ηY : SAV.spec ℂ_[p] FY ⟶ qY.curve.baseChange ℂ_[p]) (hηY : Mono ηY.left)
    (ηΩ : SAV.spec ℂ_[p] F ⟶ qD.curve.baseChange ℂ_[p]) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
    (hDY : ηΩ ≫ (baseChangeOver K ℂ_[p]).map (qD.map qY (mul_one (p ^ n)).symm h₁) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FY F) ≫ ηY)
    {t : Torsion 𝒥 ℂ_[p] (p ^ n)}
    (ht : t ∈ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n) :
    ∃ τ : F ≃ₐ[ℂ_[p]] F,
      ηΩ ≫ (qD.deck (Multiplicative.ofAdd t)).hom = SAV.specMap τ.toAlgHom ≫ ηΩ ∧
      ∀ y : FY, τ (algebraMap FY F y) = algebraMap FY F y := by
  obtain ⟨τ, hτ⟩ := SmoothProjCurve.exists_algEquiv_of_iso
    (Y := qD.curve.baseChangeCurve ℂ_[p]) (Y' := qD.curve.baseChangeCurve ℂ_[p])
    (qD.deck (Multiplicative.ofAdd t)) ηΩ hηΩ ηΩ hηΩ
  refine ⟨τ, hτ, fun y ↦ ?_⟩
  have hmem : torsionMap 𝒥 (mul_one (p ^ n)).symm t ∈
      subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n := by
    have h : torsionMap 𝒥 (mul_one (p ^ n)).symm t = t :=
      Subtype.ext (by rw [coe_torsionMap, one_smul])
    rwa [h]
  have hdeck : (qD.deck (Multiplicative.ofAdd t)).hom ≫
      (baseChangeOver K ℂ_[p]).map (qD.map qY (mul_one (p ^ n)).symm h₁) =
      (baseChangeOver K ℂ_[p]).map (qD.map qY (mul_one (p ^ n)).symm h₁) := by
    rw [CoverQuotient.deck_hom, toAdd_ofAdd, CoverQuotient.deckHom_map,
      CoverQuotient.deckHom_of_mem _ hmem, Category.comp_id]
  have : Mono ηY := Over.mono_of_mono_left ηY
  have key : SAV.specMap (τ.toAlgHom.comp (IsScalarTower.toAlgHom ℂ_[p] FY F)) ≫ ηY =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FY F) ≫ ηY := by
    rw [SAV.specMap_comp, Category.assoc, ← hDY, ← Category.assoc, ← hτ, Category.assoc, hdeck]
  rw [cancel_mono] at key
  exact DFunLike.congr_fun (SAV.specMap_injective key) y

/-- **The deck translations fix `w₀` and act trivially on `κ(w₀)`** (the deck clause of #2208,
second half). Let `τ` be an automorphism of `F` over `F_Y`, and `w₀` the only valuation of `F` over
`O_Y` and `𝒪_{ℂ_p}`, with `κ(w₀)` purely inseparable over `κ(O_Y)` (as D4 gives). Then `τ` maps
`w₀` to itself, and the automorphism of `κ(w₀)` that it induces fixes `κ(O_Y)`, so it is the
identity, since Frobenius is injective. -/
theorem comap_eq_and_valuation_lt_one {FY F : Type} [Field FY] [Field F] [Algebra ℂ_[p] FY]
    [Algebra ℂ_[p] F] [Algebra FY F] (τ : F ≃ₐ[ℂ_[p]] F)
    (hτ : ∀ y : FY, τ (algebraMap FY F y) = algebraMap FY F y) (OY : OverInt p FY)
    (w₀ : OverInt p F) (hw₀ : w₀.1.comap (algebraMap FY F) = OY.1)
    (huniq : ∀ w : OverInt p F, w.1.comap (algebraMap FY F) = OY.1 → w = w₀) {N : ℕ}
    (hins : ∀ y : ResidueField w₀.1, ∃ a ∈ OY.1, ∃ h : algebraMap FY F a ∈ w₀.1,
      y ^ p ^ N = residue w₀.1 ⟨algebraMap FY F a, h⟩) :
    w₀.1.comap (τ : F →+* F) = w₀.1 ∧ ∀ x ∈ w₀.1, w₀.1.valuation (τ x - x) < 1 := by
  -- `w₀ ∘ τ` lies over `𝒪_{ℂ_p}` and over `O_Y`, so it is `w₀`
  have hcomap : w₀.1.comap (τ : F →+* F) = w₀.1 := by
    have h₁ : (w₀.1.comap (τ : F →+* F)).comap (algebraMap ℂ_[p] F) = PadicComplexInt p := by
      rw [ValuationSubring.comap_comap,
        show (τ : F →+* F).comp (algebraMap ℂ_[p] F) = algebraMap ℂ_[p] F from
          RingHom.ext τ.commutes]
      exact w₀.2
    have h₂ : (w₀.1.comap (τ : F →+* F)).comap (algebraMap FY F) = OY.1 := by
      rw [ValuationSubring.comap_comap,
        show (τ : F →+* F).comp (algebraMap FY F) = algebraMap FY F from RingHom.ext hτ]
      exact hw₀
    exact congrArg Subtype.val (huniq ⟨_, h₁⟩ h₂)
  refine ⟨hcomap, fun x hx ↦ ?_⟩
  -- `τ` restricts to an automorphism `τ₀` of `w₀`, and induces `τ̄` on `κ(w₀)`
  have hmem : ∀ z, z ∈ w₀.1 ↔ (τ : F ≃+* F) z ∈ w₀.1 := fun z ↦ by
    conv_lhs => rw [← hcomap]
    rfl
  let τ₀ : w₀.1 ≃+* w₀.1 := (τ : F ≃+* F).restrict w₀.1 w₀.1 hmem
  have : IsLocalHom (τ₀ : w₀.1 →+* w₀.1) := ⟨fun a ha ↦ (isLocalHom_equiv τ₀).map_nonunit a ha⟩
  have : CharP (κ p) p := charP_κ p
  have : CharP (ResidueField w₀.1) p :=
    charP_of_injective_algebraMap (algebraMap (κ p) _).injective p
  -- `τ̄` is the identity: it fixes the residues of `O_Y`, whose `p^N`-th roots are everything
  have hbar : ∀ y, ResidueField.map (τ₀ : w₀.1 →+* w₀.1) y = y := by
    intro y
    obtain ⟨a, -, ha, hy⟩ := hins y
    have h₁ : ResidueField.map (τ₀ : w₀.1 →+* w₀.1) y ^ p ^ N = y ^ p ^ N := by
      rw [← map_pow, hy, ResidueField.map_residue]
      congr 1
      exact Subtype.ext (hτ a)
    have h₂ : (ResidueField.map (τ₀ : w₀.1 →+* w₀.1) y - y) ^ p ^ N = 0 := by
      rw [sub_pow_char_pow, h₁, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp h₂)
  have h₃ : residue w₀.1 (τ₀ ⟨x, hx⟩ - ⟨x, hx⟩) = 0 := by
    rw [map_sub, ← RingEquiv.coe_toRingHom, ← ResidueField.map_residue, hbar, sub_self]
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h₃
  exact h₃

omit [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- **(c) at one level, from D4** (step (c) of #1977). D4 (`exists_residueCurves_pullback`) for
`F/F_{D_χ}`, with the étale cover `π : 𝒴_n → 𝒳` and D3's valuations `ws` of `F_{D_χ}`, gives the
valuations `ws'` of `F`, with the central `w₀'` the only one over `O_Y`.
`exists_deck_algEquiv` and `comap_eq_and_valuation_lt_one` give the deck clause. -/
theorem exists_residueValuations_of_pullbackData (K : IntermediateField k ℂ_[p])
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    {𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))} (hp2 : p ≠ 2)
    (E : IntermediateField k ℂ_[p])
    {FX FY FDχ F : Type} [Field FX] [Field FY] [Field FDχ] [Field F]
    [Algebra ℂ_[p] FX] [Algebra ℂ_[p] FY] [Algebra ℂ_[p] FDχ] [Algebra ℂ_[p] F]
    [Algebra FX FY] [IsScalarTower ℂ_[p] FX FY] [Algebra FX FDχ] [IsScalarTower ℂ_[p] FX FDχ]
    [Algebra FDχ F] [Algebra FY F] [Algebra FX F] [IsScalarTower ℂ_[p] FDχ F]
    [IsScalarTower ℂ_[p] FY F] [IsScalarTower FX FDχ F] [IsScalarTower FX FY F]
    {FDE : Type} [Field FDE] [Algebra E FDE] [Algebra FDE FDχ] [IsScalarTower E FDE FDχ]
    {FE : Type} [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F]
    [Algebra FDE FE] [Algebra FDE F] [IsScalarTower FDE FE F] [IsScalarTower FDE FDχ F]
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (OX : OverInt p FX)
    (hOX : GoodModel.IsSpecialFibreValuation
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX OX)
    (hOX0 : TauCeti.IsFunctionField (κ p) (ResidueField OX.1))
    (hgX : TauCeti.genus (κ p) (ResidueField OX.1) = TauCeti.genus ℂ_[p] FX)
    {n : ℕ} {HD : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ n))}
    (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) HD)
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    (h₁ : HD.map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
      subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)
    (ηY : SAV.spec ℂ_[p] FY ⟶ qY.curve.baseChange ℂ_[p]) (hηY : Flat ηY.left ∧ Mono ηY.left)
    (𝒴 : (qY.curve.baseChangeCurve ℂ_[p]).GoodModel (PadicComplexInt p)) (OY : OverInt p FY)
    (hOY : 𝒴.IsSpecialFibreValuation ηY OY)
    (hOY0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    (hgY : TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] FY)
    (π : 𝒴.sch ⟶ (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).sch)
    [IsFinite π.left] [Etale π.left]
    (hπ : 𝒴.genericPoint ηY ≫ π.left = Spec.map (CommRingCat.ofHom (algebraMap FX FY)) ≫
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).genericPoint ηX)
    {N : ℕ} (f : FXˣ) (hfX : OX.1.valuation f = 1)
    (hnp : ∀ c : ResidueField OX.1,
      c ^ p ≠ residue OX.1 ⟨f, (OX.1.valuation_le_one_iff _).mp hfX.le⟩)
    (pb : PowerBasis FX FDχ) (hu : pb.gen ^ (p ^ N) = algebraMap FX FDχ f)
    (hdim : pb.dim = p ^ N) [FiniteDimensional FX FY]
    (hadj : IntermediateField.adjoin FDχ (Set.range (algebraMap FY F)) = ⊤)
    (hdeg : Module.finrank FDχ F = Module.finrank FX FY)
    (ws : Finset (OverInt p FDχ))
    (hwsF : ∀ w ∈ ws, TauCeti.IsFunctionField (κ p) (ResidueField w.1))
    (hwsg : ∑ w ∈ ws, TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] FDχ)
    (w₀ : OverInt p FDχ) (hw₀ : w₀ ∈ ws) (hw₀X : w₀.1.comap (algebraMap FX FDχ) = OX.1)
    (hws0 : ∀ w ∈ ws, w ≠ w₀ → ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
      Standard.funFieldPRank p hw = 0)
    (hdef : ∀ w ∈ ws, Standard.IsDefinedOver E FDE w.1 w.2)
    (het : ∀ w ∈ ws, ∃ d : EtaleGenerator (w.1.comap (algebraMap FDE FDχ)) FE,
      IntermediateField.adjoin FDχ {algebraMap FE F d.pb.gen} = ⊤ ∧
      Module.finrank FDχ F = d.pb.dim)
    (hRHY : (TauCeti.genus ℂ_[p] FY : ℤ) - 1 =
      Module.finrank FX FY * ((TauCeti.genus ℂ_[p] FX : ℤ) - 1))
    (hRHD : (TauCeti.genus ℂ_[p] F : ℤ) - 1 =
      Module.finrank FDχ F * ((TauCeti.genus ℂ_[p] FDχ : ℤ) - 1))
    (hgF : 2 ≤ TauCeti.genus ℂ_[p] F)
    (ηΩ : SAV.spec ℂ_[p] F ⟶ qD.curve.baseChange ℂ_[p]) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
    (hDY : ηΩ ≫ (baseChangeOver K ℂ_[p]).map (qD.map qY (mul_one (p ^ n)).symm h₁) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FY F) ≫ ηY) :
    ∃ ws' : Finset (OverInt p F), ∃ w₀' ∈ ws',
      (∀ w ∈ ws', TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
      ∑ w ∈ ws', TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] F ∧
      2 ≤ TauCeti.genus ℂ_[p] F ∧
      (∀ w ∈ ws', Standard.IsDefinedOver E FE w.1 w.2) ∧
      (∀ w ∈ ws', w ≠ w₀' →
        ∃ v ∈ ws, v ≠ w₀ ∧ Nonempty (ResidueField w.1 ≃ₐ[κ p] ResidueField v.1)) ∧
      ∀ t ∈ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n,
        ∃ τF : F ≃ₐ[ℂ_[p]] F,
          ηΩ ≫ (qD.deck (Multiplicative.ofAdd t)).hom = SAV.specMap τF.toAlgHom ≫ ηΩ ∧
          w₀'.1.comap (τF : F →+* F) = w₀'.1 ∧
          ∀ x ∈ w₀'.1, w₀'.1.valuation (τF x - x) < 1 := by
  classical
  have hD4 := exists_residueCurves_pullback E (X.baseChangeCurve ℂ_[p])
    (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX hηX OX hOX hOX0 hgX
    (qY.curve.baseChangeCurve ℂ_[p]) 𝒴 ηY hηY OY hOY hOY0 hgY π hπ (Or.inl hp2) f hfX hnp pb hu
    hdim hadj hdeg ws hwsF hwsg w₀ hw₀ hw₀X hws0 hdef het hRHY hRHD
  obtain ⟨ws', hws'F, hsum', hdef', w₀', hw₀', hw₀'Y, -, -, -, hiso', huniq', hins'⟩ := hD4
  refine ⟨ws', w₀', hw₀', hws'F, hsum', hgF, hdef', fun w hw hne ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨v, hv, hvne, -, ⟨e⟩⟩ := hiso' w hw hne
    exact ⟨v, hv, hvne, ⟨e.symm⟩⟩
  · have hτ := exists_deck_algEquiv p K qD qY h₁ ηY hηY.2 ηΩ hηΩ hDY ht
    obtain ⟨τ, hτΩ, hfix⟩ := hτ
    have hc := comap_eq_and_valuation_lt_one p τ hfix OY w₀' (congrArg Subtype.val hw₀'Y) huniq'
      hins'
    exact ⟨τ, hτΩ, hc⟩

/-- **Function fields over `K` and over `L`.** Let `m : C → C'` be a morphism of curves over `K`,
with function fields `N_K`, `N'_K` over `K` and `N`, `N'` over `L` of the base changes, all
compatible with the generic points. Then the two maps `N'_K → N`, through `N'` and through
`N_K`, agree. -/
theorem algebraMap_comp_eq_of_baseChange {K L : Type} [Field K] [Field L] [Algebra K L]
    {C C' : SmoothProjCurve K} (m : C.toOver ⟶ C'.toOver)
    {N N' NK NK' : Type} [Field N] [Field N'] [Field NK] [Field NK'] [Algebra L N] [Algebra L N']
    [Algebra K NK] [Algebra K NK'] [Algebra NK N] [Algebra NK' N'] [Algebra N' N]
    [IsScalarTower L N' N]
    (η : SAV.spec L N ⟶ C.baseChange L) (η' : SAV.spec L N' ⟶ C'.baseChange L)
    (ηK : SAV.spec K NK ⟶ C.toOver) (ηK' : SAV.spec K NK' ⟶ C'.toOver) (hηK' : Mono ηK'.left)
    (hc : η.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap NK N)) ≫ ηK.left)
    (hc' : η'.left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap NK' N')) ≫ ηK'.left)
    (φK : NK' →ₐ[K] NK) (hφK : ηK ≫ m = SAV.specMap φK ≫ ηK')
    (hm : η ≫ (baseChangeOver K L).map m = SAV.specMap (IsScalarTower.toAlgHom L N' N) ≫ η') :
    (algebraMap N' N).comp (algebraMap NK' N') = (algebraMap NK N).comp φK.toRingHom := by
  have hm' : η.left ≫ ((baseChangeOver K L).map m).left =
      Spec.map (CommRingCat.ofHom (algebraMap N' N)) ≫ η'.left := by
    have e : (SAV.specMap (IsScalarTower.toAlgHom L N' N)).left =
        Spec.map (CommRingCat.ofHom (algebraMap N' N)) := rfl
    have := congrArg Over.Hom.left hm
    rwa [Over.comp_left, Over.comp_left, e] at this
  have hφK' : ηK.left ≫ m.left = Spec.map (CommRingCat.ofHom φK.toRingHom) ≫ ηK'.left := by
    have e : (SAV.specMap φK).left = Spec.map (CommRingCat.ofHom φK.toRingHom) := rfl
    have := congrArg Over.Hom.left hφK
    rwa [Over.comp_left, Over.comp_left, e] at this
  have hw := (isPullback_overPullback_map (Spec.map (CommRingCat.ofHom (algebraMap K L))) m).w
  suffices h : CommRingCat.ofHom ((algebraMap N' N).comp (algebraMap NK' N')) =
      CommRingCat.ofHom ((algebraMap NK N).comp φK.toRingHom) from
    congrArg CommRingCat.Hom.hom h
  apply Spec.map_injective
  rw [← cancel_mono ηK'.left, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp,
    Spec.map_comp, Category.assoc, Category.assoc, ← hc', ← hφK', ← Category.assoc, ← hm',
    Category.assoc, ← hw, ← Category.assoc, hc, Category.assoc]

/-- **D4's inputs `hdef` and `het` at `E`.** The function field `F_{D_χ,E}` of `D_χ` over `E`, the
subfield of `F_{D_χ}` generated by `F_{D_χ,K}` and `E`, maps to `F_E`. (b′) gives `hdef` for it,
and `exists_etaleGenerator_of_isPullback` gives `het`; then
`exists_residueValuations_of_pullbackData`. -/
theorem exists_residueValuations_of_fibreData (K : IntermediateField k ℂ_[p])
    [FiniteDimensional k K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    {𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))} (hp2 : p ≠ 2)
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] [Algebra K E]
    [IsScalarTower K E ℂ_[p]]
    {FX FY FDχ F : Type} [Field FX] [Field FY] [Field FDχ] [Field F]
    [Algebra ℂ_[p] FX] [Algebra ℂ_[p] FY] [Algebra ℂ_[p] FDχ] [Algebra ℂ_[p] F]
    [Algebra FX FY] [IsScalarTower ℂ_[p] FX FY] [Algebra FX FDχ] [IsScalarTower ℂ_[p] FX FDχ]
    [Algebra FDχ F] [Algebra FY F] [Algebra FX F] [IsScalarTower ℂ_[p] FDχ F]
    [IsScalarTower ℂ_[p] FY F] [IsScalarTower FX FDχ F] [IsScalarTower FX FY F]
    {FE : Type} [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F]
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (OX : OverInt p FX)
    (hOX : GoodModel.IsSpecialFibreValuation
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX OX)
    (hOX0 : TauCeti.IsFunctionField (κ p) (ResidueField OX.1))
    (hgX : TauCeti.genus (κ p) (ResidueField OX.1) = TauCeti.genus ℂ_[p] FX)
    {b n : ℕ} (hn : b ≤ n) {Hχ : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ b))}
    {HD : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ n))}
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) Hχ) (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) HD)
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    (h₁ : HD.map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
      subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)
    (h₂ : HD.map (torsionMap 𝒥 (pow_mul_pow_sub p hn).symm) ≤ Hχ)
    (hpb : IsPullback (qD.map qY (mul_one (p ^ n)).symm h₁)
      (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) qY.toCurve qχ.toCurve)
    {FKχ : Type} [Field FKχ] [Algebra K FKχ] (ηKχ : SAV.spec K FKχ ⟶ qχ.curve.toOver)
    (hηKχ : Flat ηKχ.left ∧ Mono ηKχ.left) [Algebra FKχ FDχ] [IsScalarTower K FKχ FDχ]
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left)
    (hχK : ηχ.left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap FKχ FDχ)) ≫ ηKχ.left)
    {FK : Type} [Field FK] [Algebra K FK] (ηK : SAV.spec K FK ⟶ qD.curve.toOver)
    (hηK : Flat ηK.left ∧ Mono ηK.left) [Algebra FK F] [IsScalarTower K FK F]
    (ηΩ : SAV.spec ℂ_[p] F ⟶ qD.curve.baseChange ℂ_[p]) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
    (hΩK : ηΩ.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap FK F)) ≫ ηK.left)
    (hFE : Set.range (algebraMap FE F) =
      (Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F)) : Set F))
    (hDχ : ηΩ ≫ (baseChangeOver K ℂ_[p]).map (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FDχ F) ≫ ηχ)
    (ηY : SAV.spec ℂ_[p] FY ⟶ qY.curve.baseChange ℂ_[p]) (hηY : Flat ηY.left ∧ Mono ηY.left)
    (hDY : ηΩ ≫ (baseChangeOver K ℂ_[p]).map (qD.map qY (mul_one (p ^ n)).symm h₁) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FY F) ≫ ηY)
    (𝒴 : (qY.curve.baseChangeCurve ℂ_[p]).GoodModel (PadicComplexInt p)) (OY : OverInt p FY)
    (hOY : 𝒴.IsSpecialFibreValuation ηY OY)
    (hOY0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    (hgY : TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] FY)
    (π : 𝒴.sch ⟶ (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).sch)
    [IsFinite π.left] [Etale π.left]
    (hπ : 𝒴.genericPoint ηY ≫ π.left = Spec.map (CommRingCat.ofHom (algebraMap FX FY)) ≫
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).genericPoint ηX)
    (f : FXˣ) (hfX : OX.1.valuation f = 1)
    (hnp : ∀ c : ResidueField OX.1,
      c ^ p ≠ residue OX.1 ⟨f, (OX.1.valuation_le_one_iff _).mp hfX.le⟩)
    (pb : PowerBasis FX FDχ) (hu : pb.gen ^ (p ^ b) = algebraMap FX FDχ f)
    (hdim : pb.dim = p ^ b) [FiniteDimensional FX FY]
    (hadj : IntermediateField.adjoin FDχ (Set.range (algebraMap FY F)) = ⊤)
    (hdeg : Module.finrank FDχ F = Module.finrank FX FY)
    (ws : Finset (OverInt p FDχ))
    (hwsF : ∀ w ∈ ws, TauCeti.IsFunctionField (κ p) (ResidueField w.1))
    (hwsg : ∑ w ∈ ws, TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] FDχ)
    (w₀ : OverInt p FDχ) (hw₀ : w₀ ∈ ws) (hw₀X : w₀.1.comap (algebraMap FX FDχ) = OX.1)
    (hws0 : ∀ w ∈ ws, w ≠ w₀ → ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
      Standard.funFieldPRank p hw = 0)
    (hdefE : ∀ (FE' : Type) [Field FE'] [Algebra E FE'] [Algebra FE' FDχ]
      [IsScalarTower E FE' FDχ], Set.range (algebraMap FE' FDχ) =
        (Subfield.closure (Set.range (algebraMap FKχ FDχ) ∪ Set.range (algebraMap E FDχ)) :
          Set FDχ) → ∀ w ∈ ws, Standard.IsDefinedOver E FE' w.1 w.2)
    (hRHY : (TauCeti.genus ℂ_[p] FY : ℤ) - 1 =
      Module.finrank FX FY * ((TauCeti.genus ℂ_[p] FX : ℤ) - 1))
    (hRHD : (TauCeti.genus ℂ_[p] F : ℤ) - 1 =
      Module.finrank FDχ F * ((TauCeti.genus ℂ_[p] FDχ : ℤ) - 1))
    (hgF : 2 ≤ TauCeti.genus ℂ_[p] F) :
    ∃ ws' : Finset (OverInt p F), ∃ w₀' ∈ ws',
      (∀ w ∈ ws', TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
      ∑ w ∈ ws', TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] F ∧
      2 ≤ TauCeti.genus ℂ_[p] F ∧
      (∀ w ∈ ws', Standard.IsDefinedOver E FE w.1 w.2) ∧
      (∀ w ∈ ws', w ≠ w₀' →
        ∃ v ∈ ws, v ≠ w₀ ∧ Nonempty (ResidueField w.1 ≃ₐ[κ p] ResidueField v.1)) ∧
      ∀ t ∈ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n,
        ∃ τF : F ≃ₐ[ℂ_[p]] F,
          ηΩ ≫ (qD.deck (Multiplicative.ofAdd t)).hom = SAV.specMap τF.toAlgHom ≫ ηΩ ∧
          w₀'.1.comap (τF : F →+* F) = w₀'.1 ∧
          ∀ x ∈ w₀'.1, w₀'.1.valuation (τF x - x) < 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  -- the map `F_{D_χ,K} → F_K` of the function fields over `K`
  have hsK : Surjective (qD.map qχ (pow_mul_pow_sub p hn).symm h₂).left :=
    MorphismProperty.of_isPullback ((Over.forget _).map_isPullback hpb)
      (qY.surjective_toCurve (pow_pos (Fact.out : p.Prime).pos n))
  have hφK' := @exists_algHom_of_surjective K _ qD.curve qχ.curve
    (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) hsK FK FKχ _ _ _ _ ηK hηK ηKχ hηKχ
  obtain ⟨φK, hφK⟩ := hφK'
  have hKsq := algebraMap_comp_eq_of_baseChange _ ηΩ ηχ ηK ηKχ hηKχ.2 hΩK hχK φK hφK hDχ
  -- `F_{D_χ,E}`, the closure of `F_{D_χ,K}` and `E` in `F_{D_χ}`, maps to `F_E`
  let SD : Subfield FDχ :=
    Subfield.closure (Set.range (algebraMap FKχ FDχ) ∪ Set.range (algebraMap E FDχ))
  let : Algebra E SD := (RingHom.codRestrict (algebraMap E FDχ) SD
    (fun x ↦ Subfield.subset_closure (Or.inr ⟨x, rfl⟩))).toAlgebra
  have : IsScalarTower E SD FDχ := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower SD FDχ F := inferInstance
  have hmem : ∀ x : SD, algebraMap SD F x ∈ (algebraMap FE F).fieldRange := by
    intro x
    have hle : SD ≤ ((algebraMap FE F).fieldRange).comap (algebraMap FDχ F) := by
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · change algebraMap FDχ F (algebraMap FKχ FDχ a) ∈ (algebraMap FE F).fieldRange
        rw [← RingHom.comp_apply, hKsq, ← SetLike.mem_coe, RingHom.coe_fieldRange, hFE]
        exact Subfield.subset_closure (Or.inl ⟨φK a, rfl⟩)
      · change algebraMap FDχ F (algebraMap ℂ_[p] FDχ c) ∈ (algebraMap FE F).fieldRange
        rw [← IsScalarTower.algebraMap_apply, ← SetLike.mem_coe, RingHom.coe_fieldRange, hFE]
        exact Subfield.subset_closure (Or.inr ⟨c, rfl⟩)
    exact hle x.2
  let : Algebra SD FE := ((RingHom.rangeRestrictFieldEquiv (algebraMap FE F)).symm.toRingHom.comp
    ((algebraMap SD F).codRestrict _ hmem)).toAlgebra
  have : IsScalarTower SD FE F := IsScalarTower.of_algebraMap_eq fun x ↦
    (RingHom.rangeRestrictFieldEquiv_apply_symm_apply (algebraMap FE F) ⟨_, hmem x⟩).symm
  -- D3.9 and the étale generators at `E`
  have hdef := hdefE SD Subtype.range_coe
  have het : ∀ w ∈ ws, ∃ d : EtaleGenerator (w.1.comap (algebraMap SD FDχ)) FE,
      IntermediateField.adjoin FDχ {algebraMap FE F d.pb.gen} = ⊤ ∧
      Module.finrank FDχ F = d.pb.dim := fun w hw ↦
    exists_etaleGenerator_of_isPullback p K hn qχ qD qY h₁ h₂ hpb ηKχ hηKχ ηχ hηχ hχK ηK hηK ηΩ
      hηΩ hΩK hDχ E Subtype.range_coe hFE w (hwsF w hw) (hdef w hw)
  exact exists_residueValuations_of_pullbackData p K hp2 E ηX hηX OX hOX hOX0 hgX qD qY h₁ ηY
    hηY 𝒴 OY hOY hOY0 hgY π hπ f hfX hnp pb hu hdim hadj hdeg ws hwsF hwsg w₀ hw₀ hw₀X hws0
    hdef het hRHY hRHD hgF ηΩ hηΩ hDY

/-- **The residue valuations of `D_{χ,n}` at one level `n`** (step (c) of #1977). Given D3's
valuations `ws` of `F_{D_χ}` and (b′) for them at `E`, the conclusion of
`exists_residueValuations_of_isPullback` holds at level `n`: from the function fields of `Y_n` and
`D_{χ,n}` (`finrank_eq_of_isPullback`), the good model of `Y_n` (`exists_goodModel_yQuotient`),
Riemann–Hurwitz for the étale maps `Y_n → X` and `D_{χ,n} → D_χ` (`genus_sub_one_eq_of_etale`),
and `g(F) ≥ g(F_X) ≥ 2` (`two_le_genus_of_finite`). -/
theorem exists_residueValuations_of_level (K : IntermediateField k ℂ_[p])
    [FiniteDimensional k K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    {𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))} (hp2 : p ≠ 2)
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] [Algebra K E]
    [IsScalarTower K E ℂ_[p]]
    {FX FDχ : Type} [Field FX] [Field FDχ] [Algebra ℂ_[p] FX] [Algebra ℂ_[p] FDχ]
    [Algebra FX FDχ] [IsScalarTower ℂ_[p] FX FDχ]
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (hFX : IsCurveFunctionField ℂ_[p] FX) (hgFX : 2 ≤ TauCeti.genus ℂ_[p] FX)
    (OX : OverInt p FX)
    (hOX : GoodModel.IsSpecialFibreValuation
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX OX)
    (hOX0 : TauCeti.IsFunctionField (κ p) (ResidueField OX.1))
    (hgX : TauCeti.genus (κ p) (ResidueField OX.1) = TauCeti.genus ℂ_[p] FX)
    {b n : ℕ} (hn : b ≤ n) {Hχ : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ b))}
    {HD : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ n))}
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) Hχ) (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) HD)
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    (h₁ : HD.map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
      subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)
    (h₂ : HD.map (torsionMap 𝒥 (pow_mul_pow_sub p hn).symm) ≤ Hχ)
    (hpb : IsPullback (qD.map qY (mul_one (p ^ n)).symm h₁)
      (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) qY.toCurve qχ.toCurve)
    {FKχ : Type} [Field FKχ] [Algebra K FKχ] (ηKχ : SAV.spec K FKχ ⟶ qχ.curve.toOver)
    (hηKχ : Flat ηKχ.left ∧ Mono ηKχ.left) [Algebra FKχ FDχ] [IsScalarTower K FKχ FDχ]
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left)
    (hFDχ : IsCurveFunctionField ℂ_[p] FDχ)
    (hχK : ηχ.left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap FKχ FDχ)) ≫ ηKχ.left)
    (hχX : ηχ ≫ (baseChangeOver K ℂ_[p]).map (qχ.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FDχ) ≫ ηX)
    {FK : Type} [Field FK] [Algebra K FK] (ηK : SAV.spec K FK ⟶ qD.curve.toOver)
    (hηK : Flat ηK.left ∧ Mono ηK.left)
    {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FK F] [IsScalarTower K FK F]
    (hF : IsCurveFunctionField ℂ_[p] F)
    (ηΩ : SAV.spec ℂ_[p] F ⟶ qD.curve.baseChange ℂ_[p]) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
    (hΩK : ηΩ.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap FK F)) ≫ ηK.left)
    {FE : Type} [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F]
    (hFE : Set.range (algebraMap FE F) =
      (Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F)) : Set F))
    (f : FXˣ) (hfX : OX.1.valuation f = 1)
    (hnp : ∀ c : ResidueField OX.1,
      c ^ p ≠ residue OX.1 ⟨f, (OX.1.valuation_le_one_iff _).mp hfX.le⟩)
    (pb : PowerBasis FX FDχ) (hu : pb.gen ^ (p ^ b) = algebraMap FX FDχ f)
    (hdim : pb.dim = p ^ b)
    (ws : Finset (OverInt p FDχ))
    (hwsF : ∀ w ∈ ws, TauCeti.IsFunctionField (κ p) (ResidueField w.1))
    (hwsg : ∑ w ∈ ws, TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] FDχ)
    (w₀ : OverInt p FDχ) (hw₀ : w₀ ∈ ws) (hw₀X : w₀.1.comap (algebraMap FX FDχ) = OX.1)
    (hws0 : ∀ w ∈ ws, w ≠ w₀ → ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
      Standard.funFieldPRank p hw = 0)
    (hdefE : ∀ (FE' : Type) [Field FE'] [Algebra E FE'] [Algebra FE' FDχ]
      [IsScalarTower E FE' FDχ], Set.range (algebraMap FE' FDχ) =
        (Subfield.closure (Set.range (algebraMap FKχ FDχ) ∪ Set.range (algebraMap E FDχ)) :
          Set FDχ) → ∀ w ∈ ws, Standard.IsDefinedOver E FE' w.1 w.2) :
    ∃ ws' : Finset (OverInt p F), ∃ w₀' ∈ ws',
      (∀ w ∈ ws', TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
      ∑ w ∈ ws', TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] F ∧
      2 ≤ TauCeti.genus ℂ_[p] F ∧
      (∀ w ∈ ws', Standard.IsDefinedOver E FE w.1 w.2) ∧
      (∀ w ∈ ws', w ≠ w₀' →
        ∃ v ∈ ws, v ≠ w₀ ∧ Nonempty (ResidueField w.1 ≃ₐ[κ p] ResidueField v.1)) ∧
      ∀ t ∈ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n,
        ∃ τF : F ≃ₐ[ℂ_[p]] F,
          ηΩ ≫ (qD.deck (Multiplicative.ofAdd t)).hom = SAV.specMap τF.toAlgHom ≫ ηΩ ∧
          w₀'.1.comap (τF : F →+* F) = w₀'.1 ∧
          ∀ x ∈ w₀'.1, w₀'.1.valuation (τF x - x) < 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  -- `Y_n` over `ℂ_p`
  obtain ⟨-, -, -, FY, _, _, -, -, ηY, -, hFY, -, -, -, hηY, -⟩ :=
    qY.curve.exists_functionField_baseChange ℂ_[p]
  have hFYt : TauCeti.IsFunctionField ℂ_[p] FY :=
    (qY.curve.baseChangeCurve ℂ_[p]).isFunctionField_of_flat_mono ηY hηY
  -- the maps of curves over `ℂ_p`, and of their function fields
  have hpbL := (Over.forget _).map_isPullback hpb
  have hsY : Surjective qY.toCurve.left :=
    qY.surjective_toCurve (pow_pos (Fact.out : p.Prime).pos n)
  have hsχ : Surjective qχ.toCurve.left :=
    qχ.surjective_toCurve (pow_pos (Fact.out : p.Prime).pos b)
  have : IsIso (curveSelfIso (X := X)).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (curveSelfIso (X := X)).hom))
  let gY : (qY.curve.baseChangeCurve ℂ_[p]).toOver ⟶ (X.baseChangeCurve ℂ_[p]).toOver :=
    (baseChangeOver K ℂ_[p]).map (qY.toCurve ≫ (curveSelfIso (X := X)).hom)
  let gDχ : (qD.curve.baseChangeCurve ℂ_[p]).toOver ⟶ (qχ.curve.baseChangeCurve ℂ_[p]).toOver :=
    (baseChangeOver K ℂ_[p]).map (qD.map qχ (pow_mul_pow_sub p hn).symm h₂)
  let gDY : (qD.curve.baseChangeCurve ℂ_[p]).toOver ⟶ (qY.curve.baseChangeCurve ℂ_[p]).toOver :=
    (baseChangeOver K ℂ_[p]).map (qD.map qY (mul_one (p ^ n)).symm h₁)
  have : Surjective gY.left := by
    have : Surjective (qY.toCurve ≫ (curveSelfIso (X := X)).hom).left := by
      rw [Over.comp_left]; infer_instance
    exact MorphismProperty.of_isPullback (isPullback_overPullback_map _ _) this
  have : Surjective gDχ.left :=
    MorphismProperty.of_isPullback (isPullback_overPullback_map _ _)
      (MorphismProperty.of_isPullback hpbL hsY)
  have : Surjective gDY.left :=
    MorphismProperty.of_isPullback (isPullback_overPullback_map _ _)
      (MorphismProperty.of_isPullback hpbL.flip hsχ)
  have hφY' := @exists_algHom_of_surjective ℂ_[p] _ (qY.curve.baseChangeCurve ℂ_[p])
    (X.baseChangeCurve ℂ_[p]) gY ‹_› FY FX _ _ _ _ ηY hηY ηX hηX
  obtain ⟨φY, hφY⟩ := hφY'
  have hψD' := @exists_algHom_of_surjective ℂ_[p] _ (qD.curve.baseChangeCurve ℂ_[p])
    (qχ.curve.baseChangeCurve ℂ_[p]) gDχ ‹_› F FDχ _ _ _ _ ηΩ hηΩ ηχ hηχ
  obtain ⟨ψD, hψD⟩ := hψD'
  have hψY' := @exists_algHom_of_surjective ℂ_[p] _ (qD.curve.baseChangeCurve ℂ_[p])
    (qY.curve.baseChangeCurve ℂ_[p]) gDY ‹_› F FY _ _ _ _ ηΩ hηΩ ηY hηY
  obtain ⟨ψY, hψY⟩ := hψY'
  have hsq : ψD.comp (IsScalarTower.toAlgHom ℂ_[p] FX FDχ) = ψY.comp φY := by
    have : Mono ηX := have := hηX.2; Over.mono_of_mono_left ηX
    apply SAV.specMap_injective
    rw [← cancel_mono ηX, SAV.specMap_comp, SAV.specMap_comp, Category.assoc, Category.assoc,
      ← hχX, ← hφY, ← Category.assoc, ← Category.assoc, ← hψD, ← hψY, Category.assoc,
      Category.assoc]
    simp only [gY, gDχ, gDY, ← Functor.map_comp, ← Category.assoc, CoverQuotient.map_toCurve]
  let : Algebra FX FY := φY.toRingHom.toAlgebra
  let : Algebra FDχ F := ψD.toRingHom.toAlgebra
  let : Algebra FY F := ψY.toRingHom.toAlgebra
  let : Algebra FX F := (ψD.toRingHom.comp (algebraMap FX FDχ)).toAlgebra
  have : IsScalarTower ℂ_[p] FX FY := IsScalarTower.of_algebraMap_eq fun c ↦ (φY.commutes c).symm
  have : IsScalarTower ℂ_[p] FDχ F := IsScalarTower.of_algebraMap_eq fun c ↦ (ψD.commutes c).symm
  have : IsScalarTower ℂ_[p] FY F := IsScalarTower.of_algebraMap_eq fun c ↦ (ψY.commutes c).symm
  have : IsScalarTower FX FDχ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower FX FY F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ DFunLike.congr_fun hsq x
  have : IsScalarTower ℂ_[p] FX F := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [← ψD.commutes c, IsScalarTower.algebraMap_apply ℂ_[p] FX FDχ c]
    rfl
  -- the function fields of the fibre product
  have hS2 := finrank_eq_of_isPullback p K hn qχ qD qY h₁ h₂ hpb ηX hηX ηY hηY ηχ hηχ ηΩ hηΩ hφY
    hψY hψD
  obtain ⟨hfinY, hadj, hdeg⟩ := hS2
  -- the good model of `Y_n` and its central valuation
  have hYm := exists_goodModel_yQuotient p K 𝒥 z 𝒢 qY ηX ηY hφY
  obtain ⟨hYfin, hYet, 𝒴, π, hπfin, hπet, hπ⟩ := hYm
  have hOY' := GoodModel.exists_isSpecialFibreValuation hFYt 𝒴 ηY hηY
  obtain ⟨OY, hOY, hOY0⟩ := hOY'
  have hgY := Standard.genus_residueField_eq_of_isSpecialFibreValuation hFYt 𝒴 ηY hηY OY hOY hOY0
  -- Riemann–Hurwitz for the étale maps `Y_n → X` and `D_{χ,n} → D_χ`
  have : IsFinite gY.left := by
    have : IsFinite (qY.toCurve ≫ (curveSelfIso (X := X)).hom).left := by
      rw [Over.comp_left]; infer_instance
    exact MorphismProperty.of_isPullback (isPullback_overPullback_map _ _) this
  have : Etale gY.left := by
    have : Etale (qY.toCurve ≫ (curveSelfIso (X := X)).hom).left := by
      rw [Over.comp_left]; infer_instance
    exact MorphismProperty.of_isPullback (isPullback_overPullback_map _ _) this
  have : IsFinite gDχ.left :=
    MorphismProperty.of_isPullback (isPullback_overPullback_map _ _)
      (MorphismProperty.of_isPullback hpbL hYfin)
  have : Etale gDχ.left :=
    MorphismProperty.of_isPullback (isPullback_overPullback_map _ _)
      (MorphismProperty.of_isPullback hpbL hYet)
  have : FiniteDimensional FDχ F :=
    Module.finite_of_finrank_pos (by rw [hdeg]; exact Module.finrank_pos)
  have hRHY := genus_sub_one_eq_of_etale gY hFY hFX ηY hηY ηX hηX hφY
  have hRHD := genus_sub_one_eq_of_etale gDχ hF hFDχ ηΩ hηΩ ηχ hηχ hψD
  -- `2 ≤ g(F)`, since `F` is finite over `F_X`
  have : FiniteDimensional FX FDχ := pb.finite
  have : FiniteDimensional FX F := Module.Finite.trans FDχ F
  have hgF : 2 ≤ TauCeti.genus ℂ_[p] F := by
    rw [← genus_eq_tauCeti] at hgFX ⊢
    exact two_le_genus_of_finite hFX hF hgFX
  exact exists_residueValuations_of_fibreData p K hp2 E ηX hηX OX hOX hOX0 hgX hn qχ qD qY h₁
    h₂ hpb ηKχ hηKχ ηχ hηχ hχK ηK hηK ηΩ hηΩ hΩK hFE hψD ηY hηY hψY 𝒴 OY hOY hOY0 hgY π hπ f hfX
    hnp pb hu hdim hadj hdeg ws hwsF hwsg w₀ hw₀ hw₀X hws0 hdefE hRHY hRHD hgF

end SplitPieces

end SectionConjecture
