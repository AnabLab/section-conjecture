import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.AbelianVarieties.GoodReductionHom

/-!
# Extensions of homomorphisms under base change of good models

Let `φ : k →+* Ω` be a map of fields and `W` a valuation subring of `Ω` lying over the valuation
subring `O` of `k`.

* `SAVGoodModel.baseChange_generic_hom`: the identification of the generic fibre of the base
  change `𝒜 ×_O W` (`SAVGoodModel.baseChange`) with `B` is the pasting of pullbacks
  (`SmoothProjCurve.GoodModel.genericFibreBaseChangeIso`), followed by the base change of the
  generic fibre of `𝒜` and by `e : A_Ω ≅ B`.
* `SAVGoodModel.isExtension_baseChange`: if `F : 𝒜 → ℬ` extends `f : A → B` on good models over
  `O`, then the base change of `F` to `W` extends any `f' : A' → B'` that corresponds to the base
  change of `f` under the identifications `A_Ω ≅ A'` and `B_Ω ≅ B'`.
* `SAVGoodModel.pullbackCompIso`: for `c = a ≫ b` and an isomorphism `u : Y_b ≅ Z`, the
  isomorphism `Y_c ≅ Z_a`. It respects group laws (`isMonHom_pullbackCompIso`) and is natural
  (`pullbackCompIso_naturality`, and `pullbackCompIso_naturality_of_heq` for objects that are
  only definitionally equal to the pullbacks).
* `SAVGoodModel.ofTCBaseChangeIso`: the scheme of `A_L` is the pullback of the scheme of `A`;
  under it, the pullback of a homomorphism `f` is its base change `f_L`
  (`pullback_map_ofTCHom_comp_ofTCBaseChangeIso`).

These are used in `Standard/GoodModelUnramifiedDescent.lean`, to compare the special fibre of a
good model with the special fibre of a good model over an unramified extension.

The identifications of generic fibres are defined through group objects (`Mon`). Lean's kernel
compares them slowly with their underlying morphisms in `Over`, so the comparisons below go
through `SAVGoodModel.genericMonIso` and through an abstract square of schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.SAVGoodModel

open SmoothProjCurve.GoodModel (comapRingHom genericFibreBaseChangeIso spec_map_comp_comapRingHom)

/-- The underlying morphism of `monPullbackCongr` is `eqToHom`. -/
theorem monPullbackCongr_hom_hom {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (M : Mon (Over Y)) :
    (monPullbackCongr h M).hom.hom =
      eqToHom (congrArg (fun φ => (Over.pullback φ).obj M.X) h) := by
  subst h
  rfl

/-- Pullback along equal morphisms is natural, through `eqToHom`. -/
theorem pullback_map_comp_eqToHom {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) {Y₁ Y₂ : Over Y}
    (F : Y₁ ⟶ Y₂) :
    (Over.pullback f).map F ≫ eqToHom (congrArg (fun φ => (Over.pullback φ).obj Y₂) h) =
      eqToHom (congrArg (fun φ => (Over.pullback φ).obj Y₁) h) ≫ (Over.pullback g).map F := by
  subst h
  simp

/-! ### Pullback along a composite -/

section Comp

variable {X T S : Scheme} {a : X ⟶ T} {b : T ⟶ S} {c : X ⟶ S}

/-- For `c = a ≫ b` and an isomorphism `u : Y ×_S T ≅ Z` over `T`, the isomorphism
`Y ×_S X ≅ Z ×_T X` over `X`. -/
def pullbackCompIso (h : c = a ≫ b) (Y : Over S) {Z : Over T}
    (u : (Over.pullback b).obj Y ≅ Z) : (Over.pullback c).obj Y ≅ (Over.pullback a).obj Z :=
  eqToIso (congrArg (fun φ => (Over.pullback φ).obj Y) h) ≪≫ (Over.pullbackComp a b).app Y ≪≫
    (Over.pullback a).mapIso u

set_option synthInstance.maxHeartbeats 65000 in
/-- `pullbackCompIso` as an isomorphism of group objects. -/
private def pullbackCompMonIso (h : c = a ≫ b) (Y : Over S) [MonObj Y] {Z : Over T} [MonObj Z]
    (u : (Over.pullback b).obj Y ≅ Z) [IsMonHom u.hom] :
    (Over.pullback c).mapMon.obj (Mon.mk Y) ≅ (Over.pullback a).mapMon.obj (Mon.mk Z) :=
  monPullbackCongr h (Mon.mk Y) ≪≫
    (Functor.mapMonNatIso (Over.pullbackComp a b)).app (Mon.mk Y) ≪≫
    Functor.mapMonCompIso.app (Mon.mk Y) ≪≫
    (Over.pullback a).mapMon.mapIso (Mon.mkIso' (M := (Over.pullback b).obj Y) u)

set_option synthInstance.maxHeartbeats 65000 in
/-- `pullbackCompIso` respects the group laws. -/
instance isMonHom_pullbackCompIso (h : c = a ≫ b) (Y : Over S) [MonObj Y] {Z : Over T}
    [MonObj Z] (u : (Over.pullback b).obj Y ≅ Z) [IsMonHom u.hom] :
    IsMonHom (pullbackCompIso h Y u).hom := by
  have e : (pullbackCompMonIso h Y u).hom.hom = (monPullbackCongr h (Mon.mk Y)).hom.hom ≫
      (Over.pullbackComp a b).hom.app Y ≫ 𝟙 _ ≫ (Over.pullback a).map u.hom :=
    rfl
  rw [monPullbackCongr_hom_hom, Category.id_comp] at e
  have e' : (pullbackCompIso h Y u).hom = (pullbackCompMonIso h Y u).hom.hom := by
    rw [e]
    rfl
  rw [e']
  exact (pullbackCompMonIso h Y u).hom.isMonHom_hom

/-- `pullbackCompIso` is natural. -/
theorem pullbackCompIso_naturality (h : c = a ≫ b) {Y₁ Y₂ : Over S} {Z₁ Z₂ : Over T}
    (u₁ : (Over.pullback b).obj Y₁ ≅ Z₁) (u₂ : (Over.pullback b).obj Y₂ ≅ Z₂) (F : Y₁ ⟶ Y₂)
    (G : Z₁ ⟶ Z₂) (hG : (Over.pullback b).map F ≫ u₂.hom = u₁.hom ≫ G) :
    (Over.pullback c).map F ≫ (pullbackCompIso h Y₂ u₂).hom =
      (pullbackCompIso h Y₁ u₁).hom ≫ (Over.pullback a).map G := by
  have h₁ : (Over.pullback c).map F ≫ eqToHom (congrArg (fun φ => (Over.pullback φ).obj Y₂) h) =
      eqToHom (congrArg (fun φ => (Over.pullback φ).obj Y₁) h) ≫
        (Over.pullback (a ≫ b)).map F :=
    pullback_map_comp_eqToHom h F
  have h₂ : (Over.pullback (a ≫ b)).map F ≫ (Over.pullbackComp a b).hom.app Y₂ =
      (Over.pullbackComp a b).hom.app Y₁ ≫ (Over.pullback a).map ((Over.pullback b).map F) :=
    (Over.pullbackComp a b).hom.naturality F
  have h₃ : (Over.pullback a).map ((Over.pullback b).map F) ≫ (Over.pullback a).map u₂.hom =
      (Over.pullback a).map u₁.hom ≫ (Over.pullback a).map G := by
    rw [← Functor.map_comp, hG, Functor.map_comp]
  simp only [pullbackCompIso, Iso.trans_hom, eqToIso.hom, Iso.app_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

/-- `pullbackCompIso_naturality`, for a morphism `F'` and isomorphisms `v₁`, `v₂` given on objects
`P₁`, `P₂` equal to the pullbacks `Y₁ ×_S T`, `Y₂ ×_S T`. This is useful when the pullbacks are
only definitionally equal to the objects at hand, such as the underlying scheme of a base change of
a good model (`SAVGoodModel.baseChange`). -/
theorem pullbackCompIso_naturality_of_heq (h : c = a ≫ b) {Y₁ Y₂ : Over S} {Z₁ Z₂ : Over T}
    (u₁ : (Over.pullback b).obj Y₁ ≅ Z₁) (u₂ : (Over.pullback b).obj Y₂ ≅ Z₂) (F : Y₁ ⟶ Y₂)
    (G : Z₁ ⟶ Z₂) {P₁ P₂ : Over T} (hP₁ : (Over.pullback b).obj Y₁ = P₁)
    (hP₂ : (Over.pullback b).obj Y₂ = P₂) (F' : P₁ ⟶ P₂)
    (hF' : HEq ((Over.pullback b).map F) F') (v₁ : P₁ ≅ Z₁) (hv₁ : HEq u₁ v₁) (v₂ : P₂ ≅ Z₂)
    (hv₂ : HEq u₂ v₂) (hG : F' ≫ v₂.hom = v₁.hom ≫ G) :
    (Over.pullback c).map F ≫ (pullbackCompIso h Y₂ u₂).hom =
      (pullbackCompIso h Y₁ u₁).hom ≫ (Over.pullback a).map G := by
  subst hP₁ hP₂
  obtain rfl := eq_of_heq hF'
  obtain rfl := eq_of_heq hv₁
  obtain rfl := eq_of_heq hv₂
  exact pullbackCompIso_naturality h u₁ u₂ F G hG

end Comp

/-! ### The generic fibre of the base change, for an abstract square -/

section Square

variable {S U T R : Scheme} (baseO : U ⟶ S) (baseF : T ⟶ U) (genF : T ⟶ R) (intF : R ⟶ S)
  (h : genF ≫ intF = baseF ≫ baseO)

set_option synthInstance.maxHeartbeats 65000 in
set_option maxHeartbeats 400000 in
/-- The isomorphism `genericMonIso` for an abstract square of schemes. -/
private def squareIso (Y : Over S) [MonObj Y] (Z : Over U) [MonObj Z]
    (e : (Over.pullback baseO).obj Y ≅ Z) [IsMonHom e.hom] (B : Over T) [MonObj B]
    (u : (Over.pullback baseF).obj Z ≅ B) [IsMonHom u.hom] :
    (Over.pullback genF).mapMon.obj ((Over.pullback intF).mapMon.obj (Mon.mk Y)) ≅ Mon.mk B :=
  (Functor.mapMonCompIso.app (Mon.mk Y)).symm ≪≫
    (Functor.mapMonNatIso (Over.pullbackComp genF intF)).symm.app (Mon.mk Y) ≪≫
    monPullbackCongr h (Mon.mk Y) ≪≫
    (Functor.mapMonNatIso (Over.pullbackComp baseF baseO)).app (Mon.mk Y) ≪≫
    (Functor.mapMonCompIso.app (Mon.mk Y)) ≪≫
    (Over.pullback baseF).mapMon.mapIso (Mon.mkIso' (M := (Over.pullback baseO).obj Y) e) ≪≫
    Mon.mkIso' u

set_option synthInstance.maxHeartbeats 65000 in
set_option maxHeartbeats 120000 in
private theorem squareIso_hom_hom (Y : Over S) [MonObj Y] (Z : Over U) [MonObj Z]
    (e : (Over.pullback baseO).obj Y ≅ Z) [IsMonHom e.hom] (B : Over T) [MonObj B]
    (u : (Over.pullback baseF).obj Z ≅ B) [IsMonHom u.hom] :
    (squareIso baseO baseF genF intF h Y Z e B u).hom.hom =
      𝟙 _ ≫ (Over.pullbackComp genF intF).inv.app Y ≫ (monPullbackCongr h (Mon.mk Y)).hom.hom ≫
        (Over.pullbackComp baseF baseO).hom.app Y ≫ 𝟙 _ ≫ (Over.pullback baseF).map e.hom ≫
          u.hom :=
  rfl

/-- The pasting of pullbacks `Y ×_S R ×_R T ≅ Y ×_S T ≅ Y ×_S U ×_U T`. -/
private abbrev pastingIso (Y : Over S) :
    (Over.pullback genF).obj ((Over.pullback intF).obj Y) ≅
      (Over.pullback baseF).obj ((Over.pullback baseO).obj Y) :=
  ((Over.pullbackComp genF intF).app Y).symm ≪≫
    eqToIso (congrArg (fun φ => (Over.pullback φ).obj Y) h) ≪≫
      (Over.pullbackComp baseF baseO).app Y

private theorem pastingIso_hom_comp (Y : Over S) {Z : Over U} {B : Over T}
    (e : (Over.pullback baseO).obj Y ⟶ Z) (u : (Over.pullback baseF).obj Z ⟶ B) :
    𝟙 _ ≫ (Over.pullbackComp genF intF).inv.app Y ≫
        eqToHom (congrArg (fun φ => (Over.pullback φ).obj Y) h) ≫
        (Over.pullbackComp baseF baseO).hom.app Y ≫ 𝟙 _ ≫ (Over.pullback baseF).map e ≫ u =
      (pastingIso baseO baseF genF intF h Y).hom ≫ (Over.pullback baseF).map e ≫ u := by
  simp

private theorem squareIso_hom_eq (Y : Over S) [MonObj Y] (Z : Over U) [MonObj Z]
    (e : (Over.pullback baseO).obj Y ≅ Z) [IsMonHom e.hom] (B : Over T) [MonObj B]
    (u : (Over.pullback baseF).obj Z ≅ B) [IsMonHom u.hom] :
    (squareIso baseO baseF genF intF h Y Z e B u).hom.hom =
      (pastingIso baseO baseF genF intF h Y).hom ≫ (Over.pullback baseF).map e.hom ≫ u.hom := by
  rw [squareIso_hom_hom, monPullbackCongr_hom_hom]
  exact pastingIso_hom_comp baseO baseF genF intF h Y e.hom u.hom

/-- The pasting of the square is natural. -/
private theorem pastingIso_naturality {Y₁ Y₂ : Over S} {Z₁ Z₂ : Over U}
    (e₁ : (Over.pullback baseO).obj Y₁ ⟶ Z₁) (e₂ : (Over.pullback baseO).obj Y₂ ⟶ Z₂)
    {B₁ B₂ : Over T} (u₁ : (Over.pullback baseF).obj Z₁ ⟶ B₁)
    (u₂ : (Over.pullback baseF).obj Z₂ ⟶ B₂) (F : Y₁ ⟶ Y₂) (G : Z₁ ⟶ Z₂) (H : B₁ ⟶ B₂)
    (hG : (Over.pullback baseO).map F ≫ e₂ = e₁ ≫ G)
    (hH : (Over.pullback baseF).map G ≫ u₂ = u₁ ≫ H) :
    (Over.pullback genF).map ((Over.pullback intF).map F) ≫
        (pastingIso baseO baseF genF intF h Y₂).hom ≫ (Over.pullback baseF).map e₂ ≫ u₂ =
      ((pastingIso baseO baseF genF intF h Y₁).hom ≫ (Over.pullback baseF).map e₁ ≫ u₁) ≫
        H := by
  have h₁ : (Over.pullback genF).map ((Over.pullback intF).map F) ≫
      (Over.pullbackComp genF intF).inv.app Y₂ =
        (Over.pullbackComp genF intF).inv.app Y₁ ≫ (Over.pullback (genF ≫ intF)).map F :=
    (Over.pullbackComp genF intF).inv.naturality F
  have h₂ := pullback_map_comp_eqToHom h F
  have h₃ : (Over.pullback (baseF ≫ baseO)).map F ≫ (Over.pullbackComp baseF baseO).hom.app Y₂ =
      (Over.pullbackComp baseF baseO).hom.app Y₁ ≫
        (Over.pullback baseF).map ((Over.pullback baseO).map F) :=
    (Over.pullbackComp baseF baseO).hom.naturality F
  have h₄ : (Over.pullback baseF).map ((Over.pullback baseO).map F) ≫
      (Over.pullback baseF).map e₂ =
        (Over.pullback baseF).map e₁ ≫ (Over.pullback baseF).map G := by
    rw [← Functor.map_comp, hG, Functor.map_comp]
  simp only [pastingIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, eqToIso.hom,
    Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, hH]

/-- `pastingIso_naturality`, transported along equalities of functors, objects and morphisms. At
the use, `Φ` and `Ψ` are the generic fibre functors, `P₁`, `P₂` the underlying schemes of base
changes of good models, and `x₁`, `x₂` their identifications of generic fibres, which are equal
to the corresponding objects and morphisms of the statement only up to unfolding definitions.
Lean's kernel compares morphisms that differ in this way slowly, so the comparison is left to
`subst`. -/
private theorem map_comp_eq_of_heq (Φ : Over R ⥤ Over T) (hΦ : Over.pullback genF = Φ)
    (Ψ : Over S ⥤ Over U) (hΨ : Over.pullback baseO = Ψ) {Y₁ Y₂ : Over S} (P₁ P₂ : Over R)
    (hP₁ : (Over.pullback intF).obj Y₁ = P₁) (hP₂ : (Over.pullback intF).obj Y₂ = P₂)
    (F : Y₁ ⟶ Y₂) (F' : P₁ ⟶ P₂) (hF' : HEq ((Over.pullback intF).map F) F')
    {Z₁ Z₂ : Over U} {B₁ B₂ : Over T} (x₁ : Φ.obj P₁ ⟶ B₁) (x₂ : Φ.obj P₂ ⟶ B₂)
    (e₁ : Ψ.obj Y₁ ⟶ Z₁) (e₂ : Ψ.obj Y₂ ⟶ Z₂) (e₁' : (Over.pullback baseO).obj Y₁ ⟶ Z₁)
    (e₂' : (Over.pullback baseO).obj Y₂ ⟶ Z₂) (he₁ : HEq e₁' e₁) (he₂ : HEq e₂' e₂)
    (u₁ : (Over.pullback baseF).obj Z₁ ⟶ B₁) (u₂ : (Over.pullback baseF).obj Z₂ ⟶ B₂)
    (hx₁ : HEq ((pastingIso baseO baseF genF intF h Y₁).hom ≫ (Over.pullback baseF).map e₁' ≫
      u₁) x₁)
    (hx₂ : HEq ((pastingIso baseO baseF genF intF h Y₂).hom ≫ (Over.pullback baseF).map e₂' ≫
      u₂) x₂)
    (G : Z₁ ⟶ Z₂) (H : B₁ ⟶ B₂) (hG : Ψ.map F ≫ e₂ = e₁ ≫ G)
    (hH : (Over.pullback baseF).map G ≫ u₂ = u₁ ≫ H) :
    Φ.map F' ≫ x₂ = x₁ ≫ H := by
  subst hΦ hΨ hP₁ hP₂
  obtain rfl := eq_of_heq hF'
  obtain rfl := eq_of_heq he₁
  obtain rfl := eq_of_heq he₂
  obtain rfl := eq_of_heq hx₁
  obtain rfl := eq_of_heq hx₂
  exact pastingIso_naturality baseO baseF genF intF h e₁' e₂' u₁ u₂ F G H hG hH

end Square

/-! ### Base change of abelian varieties and their schemes -/

section OfTC

variable {K : Type} [Field K]

/-- The scheme of `A_L` is the pullback to `Spec L` of the scheme of `A`: the identification used
to base change good models of `A` (`SAVGoodModel.baseChange`). -/
def ofTCBaseChangeIso (A : AbelianVariety K) (L : Type) [Field L] [Algebra K L] :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj (ofTC A).sch ≅
      (ofTC (A.baseChange L)).sch :=
  Iso.refl _

/-- `ofTCBaseChangeIso` is an isomorphism of group schemes. -/
instance (A : AbelianVariety K) (L : Type) [Field L] [Algebra K L] :
    IsMonHom (ofTCBaseChangeIso A L).hom :=
  inferInstanceAs (IsMonHom (𝟙 _))

/-- The pullback of a homomorphism `f : A → B` to `Spec L` is its base change `f_L`, through
`ofTCBaseChangeIso`. -/
theorem pullback_map_ofTCHom_comp_ofTCBaseChangeIso {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type) [Field L] [Algebra K L] :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map (ofTCHom f) ≫
        (ofTCBaseChangeIso B L).hom =
      (ofTCBaseChangeIso A L).hom ≫ ofTCHom (AbelianVariety.Hom.baseChange f L) := by
  rw [ofTCHom, ofTCHom, AbelianVariety.Hom.toOverHom_baseChange]
  erw [eqToHom_refl, eqToHom_refl]
  exact (Category.comp_id _).trans
    ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))).symm

end OfTC

/-! ### Base change of good models -/

variable {k Ω : Type} [Field k] [Field Ω] {O : ValuationSubring k} {W : ValuationSubring Ω}

section Generic

variable {A : SAV.AbVar k} (𝒜 : A.GoodModel O) (φ : k →+* Ω) (hW : W.comap φ = O)
  (B : SAV.AbVar Ω) (e : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj A.sch ≅ B.sch)
  [IsMonHom e.hom]

private theorem baseChange_generic_hom_eq_genericMonIso :
    (baseChange 𝒜 φ hW B e).generic.hom = (genericMonIso 𝒜 φ hW B e).hom.hom :=
  rfl

set_option synthInstance.maxHeartbeats 65000 in
private theorem genericMonIso_hom_hom_eq_squareIso :
    (genericMonIso 𝒜 φ hW B e).hom.hom =
      (squareIso _ _ _ _ (spec_map_comp_comapRingHom φ hW) 𝒜.sch A.sch 𝒜.generic B.sch
        e).hom.hom :=
  rfl

set_option synthInstance.maxHeartbeats 65000 in
/-- **The generic fibre of the base change.** The identification of the generic fibre of
`𝒜 ×_O W` with `B` is the pasting of pullbacks, followed by the base change of the identification
of the generic fibre of `𝒜` with `A` and by `e : A_Ω ≅ B`. -/
theorem baseChange_generic_hom :
    (baseChange 𝒜 φ hW B e).generic.hom =
      (genericFibreBaseChangeIso φ hW 𝒜.sch).hom ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom φ))).map 𝒜.generic.hom ≫ e.hom :=
  (baseChange_generic_hom_eq_genericMonIso 𝒜 φ hW B e).trans
    ((genericMonIso_hom_hom_eq_squareIso 𝒜 φ hW B e).trans
      (squareIso_hom_eq _ _ _ _ (spec_map_comp_comapRingHom φ hW) 𝒜.sch A.sch 𝒜.generic B.sch e))

end Generic

/-- **Extensions under base change.** If `F : 𝒜 → ℬ` extends `f : A → B` on good models over `O`,
then the base change of `F` to `W` extends `f' : A' → B'` on the base-changed good models, for any
`f'` that corresponds to `f_Ω` under the identifications `eA : A_Ω ≅ A'` and `eB : B_Ω ≅ B'`. -/
theorem isExtension_baseChange {A B : AbelianVariety k} {A' B' : AbelianVariety Ω}
    {𝒜 : (ofTC A).GoodModel O} {ℬ : (ofTC B).GoodModel O} {f : A ⟶ B} {F : 𝒜.sch ⟶ ℬ.sch}
    (hF : 𝒜.IsExtension ℬ f F) (φ : k →+* Ω) (hW : W.comap φ = O)
    (eA : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj (ofTC A).sch ≅ (ofTC A').sch)
    [IsMonHom eA.hom]
    (eB : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj (ofTC B).sch ≅ (ofTC B').sch)
    [IsMonHom eB.hom] (f' : A' ⟶ B')
    (hf : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).map (ofTCHom f) ≫ eB.hom =
      eA.hom ≫ ofTCHom f') :
    (baseChange 𝒜 φ hW (ofTC A') eA).IsExtension (baseChange ℬ φ hW (ofTC B') eB) f'
      ((Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).map F) := by
  have := hF.1
  refine ⟨inferInstanceAs
    (IsMonHom ((Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom φ hW)))).map F)), ?_⟩
  have h𝒜 := (baseChange_generic_hom_eq_genericMonIso 𝒜 φ hW (ofTC A') eA).trans
    ((genericMonIso_hom_hom_eq_squareIso 𝒜 φ hW (ofTC A') eA).trans (squareIso_hom_eq _ _ _ _
      (spec_map_comp_comapRingHom φ hW) 𝒜.sch (ofTC A).sch 𝒜.generic (ofTC A').sch eA))
  have hℬ := (baseChange_generic_hom_eq_genericMonIso ℬ φ hW (ofTC B') eB).trans
    ((genericMonIso_hom_hom_eq_squareIso ℬ φ hW (ofTC B') eB).trans (squareIso_hom_eq _ _ _ _
      (spec_map_comp_comapRingHom φ hW) ℬ.sch (ofTC B).sch ℬ.generic (ofTC B').sch eB))
  exact map_comp_eq_of_heq _ _ _ _ (spec_map_comp_comapRingHom φ hW) (genericFibre W) rfl
    (genericFibre O) rfl (baseChange 𝒜 φ hW (ofTC A') eA).sch (baseChange ℬ φ hW (ofTC B') eB).sch
    rfl rfl F _ HEq.rfl _ _ 𝒜.generic.hom ℬ.generic.hom _ _ HEq.rfl HEq.rfl _ _
    (heq_of_eq h𝒜.symm) (heq_of_eq hℬ.symm) (ofTCHom f) (ofTCHom f') hF.2 hf

end SectionConjecture.SAVGoodModel
