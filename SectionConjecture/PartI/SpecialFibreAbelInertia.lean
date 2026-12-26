import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Standard.AlbaneseGaloisDescent
import SectionConjecture.Standard.ClosedFibreCurve
import SectionConjecture.Standard.RelativeJacobianHenselian
import SectionConjecture.Standard.NeronMapping
import SectionConjecture.Standard.InertiaFieldRing
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.Foundations.AbelJacobiBaseChange

/-!
# The Abel map of good models on the special fibre, through the inertia field

Let `O` be a discrete valuation ring of `k` with perfect residue field `κ`, and `𝒢` good models
over `O` of a curve `X` and of its Jacobian, with the Abel map `𝒳 → 𝒜`. On the special fibre this
map is, after a translation, an Albanese map at every rational point
(`LocalCover.GoodModels.isAlbanese_closedFibre`).

Proof. Let `T` be the inertia field of a valuation `W` of `k̄` over `O`. The valuation ring
`O' = W ∩ T` is a henselian discrete valuation ring, and its residue field `κ'` is an algebraic
closure of `κ`, which is perfect (`Standard.isAlgClosed_residueField_inertiaField`). Over `O'`
the base change `𝒳'` of `𝒳` has a relative Jacobian `𝒥𝒳'`
(`SmoothProjCurve.GoodModel.exists_relativeJacobian_of_henselian`). Its generic fibre and the
base change `𝒜'` of `𝒜` are Albanese varieties of `X_T` compatibly with the Abel maps: for `𝒜'`
this is the coherence of the Abel–Jacobi maps of `𝒥` under base change
(`abelJacobi_baseChange_eq`). So the Néron mapping property identifies `𝒥𝒳'` with `𝒜'`
(`exists_iso_comp_eq_of_isAlbanese`), and the Abel map of `𝒜'` is Albanese on the special
fibre. That special fibre is the base change to `κ'` of the special fibre of `𝒜`
(`pullbackSquareIso`), and the Albanese property descends along the Galois extension `κ' / κ`
(`isAlbanese_of_baseChange`).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-! ### Translates of pointed morphisms -/

section Translate

variable {K : Type} [Field K] {Y : Over (Spec (.of K))}

/-- A morphism that sends the base point to the identity is its own translate. -/
theorem div_toUnit_eq_self {M : Over (Spec (.of K))} [GrpObj M] {y : 𝟙_ _ ⟶ Y} {b : Y ⟶ M}
    (h : y ≫ b = η[M]) : b / (toUnit Y ≫ y ≫ b) = b := by
  rw [h, ← CategoryTheory.Hom.one_def, div_one]

theorem comp_mulRight_hom {M : Over (Spec (.of K))} [GrpObj M] (c : 𝟙_ _ ⟶ M) (g : Y ⟶ M) :
    g ≫ (GrpObj.mulRight c).hom = g * (toUnit Y ≫ c) := by
  rw [GrpObj.mulRight_hom, comp_lift_assoc, Category.comp_id, ← Category.assoc,
    toUnit_unique (g ≫ toUnit M) (toUnit Y), CategoryTheory.Hom.mul_def]

theorem comp_mulRight_inv {M : Over (Spec (.of K))} [GrpObj M] (c : 𝟙_ _ ⟶ M) (g : Y ⟶ M) :
    g ≫ (GrpObj.mulRight c).inv = g / (toUnit Y ≫ c) := by
  rw [GrpObj.mulRight_inv, comp_lift_assoc, Category.comp_id, ← Category.assoc,
    toUnit_unique (g ≫ toUnit M) (toUnit Y), div_eq_mul_inv, CategoryTheory.Hom.mul_def,
    CategoryTheory.Hom.inv_def, Category.assoc]

/-- The translate of `e ≫ b` along an isomorphism `e` of pointed sources. -/
theorem isAlbanese_translate_iso_comp {Y' : Over (Spec (.of K))} (e : Y' ≅ Y)
    {y : 𝟙_ _ ⟶ Y} {y' : 𝟙_ _ ⟶ Y'} (he : y' ≫ e.hom = y) {J : AbelianVariety K}
    {b : Y ⟶ J.toOver} (h : AbelianVariety.IsAlbanese y (b / (toUnit _ ≫ y ≫ b))) :
    AbelianVariety.IsAlbanese y' ((e.hom ≫ b) / (toUnit _ ≫ y' ≫ e.hom ≫ b)) := by
  have : (e.hom ≫ b) / (toUnit _ ≫ y' ≫ e.hom ≫ b) = e.hom ≫ (b / (toUnit _ ≫ y ≫ b)) := by
    rw [GrpObj.comp_div, ← Category.assoc e.hom (toUnit Y), toUnit_unique (e.hom ≫ toUnit Y),
      reassoc_of% he]
  rw [this]
  exact isAlbanese_iso_comp e he h

/-- The translate of `e.inv ≫ b` along an isomorphism `e` of pointed sources. -/
theorem isAlbanese_translate_inv_comp {Y' : Over (Spec (.of K))} (e : Y ≅ Y')
    {y : 𝟙_ _ ⟶ Y} {y' : 𝟙_ _ ⟶ Y'} (he : y' ≫ e.inv = y) {J : AbelianVariety K}
    {b : Y ⟶ J.toOver} (h : AbelianVariety.IsAlbanese y (b / (toUnit _ ≫ y ≫ b))) :
    AbelianVariety.IsAlbanese y' ((e.inv ≫ b) / (toUnit _ ≫ y' ≫ e.inv ≫ b)) :=
  isAlbanese_translate_iso_comp e.symm he h

/-- An Albanese map is its own translate. -/
theorem isAlbanese_translate_self {y : 𝟙_ _ ⟶ Y} {J : AbelianVariety K} {b : Y ⟶ J.toOver}
    (h : AbelianVariety.IsAlbanese y b) :
    AbelianVariety.IsAlbanese y (b / (toUnit _ ≫ y ≫ b)) := by
  rw [div_toUnit_eq_self h.comp_eq_one]
  exact h

/-- The Albanese property moves along an isomorphism `e : Y' ≅ Y` of sources. -/
theorem isAlbanese_iso_comp_inv {Y' : Over (Spec (.of K))} (e : Y' ≅ Y) {y : 𝟙_ _ ⟶ Y}
    {J : AbelianVariety K} {b : Y ⟶ J.toOver} (h : AbelianVariety.IsAlbanese y b) :
    AbelianVariety.IsAlbanese (y ≫ e.inv) (e.hom ≫ b) :=
  isAlbanese_iso_comp e (by simp) h

/-- **The translate is Albanese after any isomorphism of the target**: an isomorphism of
schemes between abelian varieties is a translation followed by an isomorphism of abelian
varieties (rigidity, `Hom.equivPointed`). -/
theorem isAlbanese_translate_comp_iso {y : 𝟙_ _ ⟶ Y} {J J' : AbelianVariety K}
    {b : Y ⟶ J.toOver} (u : J.toOver ≅ J'.toOver)
    (h : AbelianVariety.IsAlbanese y (b / (toUnit _ ≫ y ≫ b))) :
    AbelianVariety.IsAlbanese y ((b ≫ u.hom) / (toUnit _ ≫ y ≫ b ≫ u.hom)) := by
  let c := η[J.toOver] ≫ u.hom
  -- `u = h₀ + c` with `h₀` pointed, hence a homomorphism
  let v : J.toOver ≅ J'.toOver := u ≪≫ (GrpObj.mulRight c).symm
  have hv : η[J.toOver] ≫ v.hom = η[J'.toOver] := by
    change η[J.toOver] ≫ u.hom ≫ (GrpObj.mulRight c).inv = _
    rw [← Category.assoc, comp_mulRight_inv]
    have h₁ : toUnit (𝟙_ (Over (Spec (.of K)))) = 𝟙 _ := toUnit_unique _ _
    simp only [h₁, Category.id_comp, c, div_self', CategoryTheory.Hom.one_def]
  have hv' : η[J'.toOver] ≫ v.inv = η[J.toOver] := by
    rw [← hv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let θ : J ≅ J' :=
    { hom := (AbelianVariety.Hom.equivPointed J J').symm ⟨v.hom, hv⟩
      inv := (AbelianVariety.Hom.equivPointed J' J).symm ⟨v.inv, hv'⟩
      hom_inv_id := AbelianVariety.Hom.toOverHom_injective (by
        rw [AbelianVariety.Hom.toOverHom_comp,
          AbelianVariety.Hom.toOverHom_equivPointed_symm_apply,
          AbelianVariety.Hom.toOverHom_equivPointed_symm_apply, Iso.hom_inv_id,
          AbelianVariety.Hom.toOverHom_id])
      inv_hom_id := AbelianVariety.Hom.toOverHom_injective (by
        rw [AbelianVariety.Hom.toOverHom_comp,
          AbelianVariety.Hom.toOverHom_equivPointed_symm_apply,
          AbelianVariety.Hom.toOverHom_equivPointed_symm_apply, Iso.inv_hom_id,
          AbelianVariety.Hom.toOverHom_id]) }
  have hθ : AbelianVariety.Hom.toOverHom θ.hom = v.hom :=
    AbelianVariety.Hom.toOverHom_equivPointed_symm_apply _
  have : IsMonHom v.hom := by rw [← hθ]; infer_instance
  have key : (b ≫ u.hom) / (toUnit _ ≫ y ≫ b ≫ u.hom) =
      (b / (toUnit _ ≫ y ≫ b)) ≫ AbelianVariety.Hom.toOverHom θ.hom := by
    rw [hθ, GrpObj.div_comp]
    change _ = (b ≫ u.hom ≫ (GrpObj.mulRight c).inv) /
      ((toUnit _ ≫ y ≫ b) ≫ u.hom ≫ (GrpObj.mulRight c).inv)
    rw [← Category.assoc b, ← Category.assoc (toUnit _ ≫ y ≫ b), comp_mulRight_inv,
      comp_mulRight_inv, div_div_div_cancel_right]
    simp only [Category.assoc]
  rw [key]
  exact h.of_iso θ

theorem isAlbanese_of_comp_hom_inv {Z : Over (Spec (.of K))} {y : 𝟙_ _ ⟶ Y}
    {J : AbelianVariety K} {b : Y ⟶ J.toOver} (u : J.toOver ≅ Z)
    (h : AbelianVariety.IsAlbanese y ((b ≫ u.hom) ≫ u.inv)) :
    AbelianVariety.IsAlbanese y b := by
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h

end Translate

/-! ### Base change of translates -/

section BaseChange

variable {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- Base change to `L` commutes with translation. -/
theorem baseChange_map_translate {Y M : Over (Spec (.of K))} [GrpObj M] (y : 𝟙_ _ ⟶ Y)
    (m : Y ⟶ M) :
    (Over.pullback sL).map (m / (toUnit _ ≫ y ≫ m)) =
      (Over.pullback sL).map m / (toUnit _ ≫ (Functor.LaxMonoidal.ε (Over.pullback sL) ≫
        (Over.pullback sL).map y) ≫ (Over.pullback sL).map m) := by
  have hu : (Over.pullback sL).map (toUnit Y) =
      toUnit _ ≫ Functor.LaxMonoidal.ε (Over.pullback sL) := by
    rw [← cancel_mono (inv (Functor.LaxMonoidal.ε (Over.pullback sL)))]
    exact toUnit_unique _ _
  rw [div_eq_mul_inv, Functor.map_mul, Functor.map_inv', ← div_eq_mul_inv, Functor.map_comp,
    Functor.map_comp, hu]
  simp only [Category.assoc]

end BaseChange

/-! ### Pasting of pullback squares -/

section Square

variable {A B C D : Scheme} {f₁ : A ⟶ B} {g₁ : B ⟶ D} {f₂ : A ⟶ C} {g₂ : C ⟶ D}

/-- Pullback along equal morphisms is natural, through `eqToHom`. -/
theorem pullback_map_eqToHom_congr {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) {V W : Over Y}
    (u : V ⟶ W) :
    (Over.pullback f).map u ≫
        eqToHom (SmoothProjCurve.GoodModel.pullback_obj_congr h W) =
      eqToHom (SmoothProjCurve.GoodModel.pullback_obj_congr h V) ≫ (Over.pullback g).map u := by
  subst h
  simp

/-- For a commutative square `f₁ ≫ g₁ = f₂ ≫ g₂`, the two iterated pullbacks agree. For the
square `Spec Ω → Spec W → Spec O`, `Spec Ω → Spec k → Spec O` this is
`SmoothProjCurve.GoodModel.genericFibreBaseChangeIso`. -/
def pullbackSquareIso (h : f₁ ≫ g₁ = f₂ ≫ g₂) (V : Over D) :
    (Over.pullback f₁).obj ((Over.pullback g₁).obj V) ≅
      (Over.pullback f₂).obj ((Over.pullback g₂).obj V) :=
  ((Over.pullbackComp f₁ g₁).app V).symm ≪≫
    eqToIso (SmoothProjCurve.GoodModel.pullback_obj_congr h V) ≪≫ (Over.pullbackComp f₂ g₂).app V

/-- `pullbackSquareIso` is natural. -/
@[reassoc]
theorem pullbackSquareIso_naturality (h : f₁ ≫ g₁ = f₂ ≫ g₂) {V W : Over D} (u : V ⟶ W) :
    (Over.pullback f₁).map ((Over.pullback g₁).map u) ≫ (pullbackSquareIso h W).hom =
      (pullbackSquareIso h V).hom ≫ (Over.pullback f₂).map ((Over.pullback g₂).map u) := by
  simp only [pullbackSquareIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    eqToIso.hom]
  have h₁ := (Over.pullbackComp f₁ g₁).inv.naturality u
  have h₂ := (Over.pullbackComp f₂ g₂).hom.naturality u
  simp only [Functor.comp_map] at h₁ h₂
  rw [reassoc_of% h₁, reassoc_of% (pullback_map_eqToHom_congr h u), h₂]
  simp only [Category.assoc]

variable {F₁ : Over B ⥤ Over A} {G₁ : Over D ⥤ Over B} {F₂ : Over C ⥤ Over A}
  {G₂ : Over D ⥤ Over C}

/-- `pullbackSquareIso` for functors equal to the pullbacks, so that a caller keeps the spelling
of its functors (`genericFibre`, `baseChangeOver`, ...) in the types. -/
def pullbackSquareIsoOfEq (h₁ : F₁ = Over.pullback f₁) (h₂ : G₁ = Over.pullback g₁)
    (h₃ : F₂ = Over.pullback f₂) (h₄ : G₂ = Over.pullback g₂) (h : f₁ ≫ g₁ = f₂ ≫ g₂)
    (V : Over D) : F₁.obj (G₁.obj V) ≅ F₂.obj (G₂.obj V) := by
  subst h₁ h₂ h₃ h₄
  exact pullbackSquareIso h V

@[reassoc]
theorem pullbackSquareIsoOfEq_naturality (h₁ : F₁ = Over.pullback f₁)
    (h₂ : G₁ = Over.pullback g₁) (h₃ : F₂ = Over.pullback f₂) (h₄ : G₂ = Over.pullback g₂)
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) {V W : Over D} (u : V ⟶ W) :
    F₁.map (G₁.map u) ≫ (pullbackSquareIsoOfEq h₁ h₂ h₃ h₄ h W).hom =
      (pullbackSquareIsoOfEq h₁ h₂ h₃ h₄ h V).hom ≫ F₂.map (G₂.map u) := by
  subst h₁ h₂ h₃ h₄
  exact pullbackSquareIso_naturality h u

end Square

/-! ### Pasting composites

The composites in the proofs below change the spelling of their middle objects (for instance
`(A.baseChange L).toOver` against a pullback of `A.toOver`). Rewriting does not see through these
spellings, so the bookkeeping is done once here, over arbitrary objects. -/

section Paste

variable {𝒞 : Type*} [Category 𝒞]

theorem comp_comp_comp_eq_of_squares {A B C D E F N : 𝒞} {x : A ⟶ B} {p : B ⟶ C} {q : A ⟶ D}
    {b : D ⟶ C} {m : C ⟶ E} {n : D ⟶ N} {e : N ⟶ E} {v : E ⟶ F} {w : N ⟶ F}
    (h₁ : x ≫ p = q ≫ b) (h₂ : b ≫ m = n ≫ e) (h₃ : e ≫ v = w) :
    x ≫ p ≫ m ≫ v = (q ≫ n) ≫ w := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc]

theorem comp_eq_comp_inv_comp_of_squares {A B C D E H P : 𝒞} {q : A ⟶ B} {c : B ⟶ E}
    {I : E ⟶ H} {L : B ⟶ H} {a : A ⟶ C} (i : C ≅ P) {φ : C ⟶ D} {b : A ⟶ D} {Q : D ⟶ E}
    (hL : L = c ≫ I) (ha : a ≫ φ = b) (h : b ≫ Q = q ≫ c) :
    q ≫ L = (a ≫ i.hom) ≫ i.inv ≫ φ ≫ Q ≫ I := by
  rw [hL, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% ha, reassoc_of% h]

end Paste

/-! ### Abel–Jacobi maps under base change -/

section AbelJacobi

variable {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- The base change `y_L` of a rational point `y` of `W`, projected to `W`, is `Spec L → Spec K`
followed by `y`. -/
@[reassoc]
theorem baseChangePoint_left_fst {W : Over (Spec (.of K))} (y : 𝟙_ (Over (Spec (.of K))) ⟶ W) :
    (Functor.LaxMonoidal.ε (Over.pullback sL) ≫ (Over.pullback sL).map y).left ≫
      pullback.fst W.hom sL = sL ≫ y.left := by
  have hε : (Functor.LaxMonoidal.ε (Over.pullback sL)).left ≫
      pullback.fst (𝟙_ (Over (Spec (.of K)))).hom sL = sL := by
    rw [Over.ε_pullback_left, IsIso.inv_comp_eq]
    exact (Category.comp_id _).symm.trans pullback.condition
  rw [Over.comp_left, Category.assoc, pullback_map_left_fst, ← Category.assoc, hε]

variable {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)

/-- **The base change of an Abel–Jacobi map is the Abel–Jacobi map at the base-changed point.**
For `z ∈ X(K)`, the base change to `L` of `𝒥.abelJacobi K z`, read on `X_L` and `J_L`, is
`𝒥.abelJacobi L z_L`. Both lie over `Spec L` and have the same projection to `J`
(`AbelJacobiSystem.abelJacobi_baseChange`). -/
theorem abelJacobi_baseChange_eq :
    (baseChangeOver K L).map ((LocalCover.curveSelfIso (X := X)).inv ≫ 𝒥.abelJacobi K z) ≫
        (avTowerOver K L 𝒥.J).hom =
      𝒥.abelJacobi L (Functor.LaxMonoidal.ε (baseChangeOver K L) ≫
        (baseChangeOver K L).map (z ≫ (LocalCover.curveSelfIso (X := X)).hom)) := by
  let i : K →ₐ[K] L := Algebra.ofId K L
  have hcs : (LocalCover.curveSelfIso (X := X)).inv.left ≫
      pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K K))) = 𝟙 _ := by
    change (LocalCover.curveSelfIso (X := X)).inv.left ≫
      (LocalCover.curveSelfIso (X := X)).hom.left = 𝟙 _
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  -- the projection `X_L → X_K` is `X_L → X ≅ X_K`
  have hproj : pullback.fst X.toOver.hom sL ≫ (LocalCover.curveSelfIso (X := X)).inv.left =
      SmoothProjCurve.baseChangeProj X.toOver i := by
    apply pullback.hom_ext
    · rw [Category.assoc, hcs, Category.comp_id, baseChangeProj_bcFst]
    · have hw : (LocalCover.curveSelfIso (X := X)).inv.left ≫
          pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K K))) =
            X.toOver.hom := Over.w (LocalCover.curveSelfIso (X := X)).inv
      rw [Category.assoc, hw, pullback.condition]
      exact (baseChangeProj_hom X.toOver i).symm
  have hy : (Functor.LaxMonoidal.ε (baseChangeOver K L) ≫
      (baseChangeOver K L).map (z ≫ (LocalCover.curveSelfIso (X := X)).hom)).left ≫
        SmoothProjCurve.baseChangeProj X.toOver i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ z.left := by
    have hhi : (LocalCover.curveSelfIso (X := X)).hom.left ≫
        (LocalCover.curveSelfIso (X := X)).inv.left = 𝟙 _ := by
      rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
    rw [← hproj, baseChangePoint_left_fst_assoc, Over.comp_left, Category.assoc, hhi,
      Category.comp_id]
    rfl
  ext1
  apply av_ext (L := L)
  · have e1 := pullback_map_left_fst (L := L)
      ((LocalCover.curveSelfIso (X := X)).inv ≫ 𝒥.abelJacobi K z)
    have e2 := avTowerOver_hom_fst (L := K) (M := L) 𝒥.J
    erw [Over.comp_left, Category.assoc, e2, ← Category.assoc, e1, Over.comp_left]
    simp only [Category.assoc]
    rw [reassoc_of% hproj]
    exact 𝒥.abelJacobi_baseChange K L i z _ hy
  · exact (Over.w _).trans (Over.w _).symm

/-- The base change of the Abel–Jacobi map at `z` is an Albanese map at the image of `z`, with
values in the base change of `J_K`. -/
theorem isAlbanese_baseChange_abelJacobi :
    AbelianVariety.IsAlbanese (J := (𝒥.J.baseChange K).baseChange L)
      (Functor.LaxMonoidal.ε (baseChangeOver K L) ≫
        (baseChangeOver K L).map (z ≫ (LocalCover.curveSelfIso (X := X)).hom))
      ((baseChangeOver K L).map ((LocalCover.curveSelfIso (X := X)).inv ≫ 𝒥.abelJacobi K z)) := by
  have h := (𝒥.isAlbanese L (Functor.LaxMonoidal.ε (baseChangeOver K L) ≫
    (baseChangeOver K L).map (z ≫ (LocalCover.curveSelfIso (X := X)).hom))).of_iso
      (avTowerIso K L 𝒥.J).symm
  rw [Iso.symm_hom, toOverHom_avTowerIso_inv, ← abelJacobi_baseChange_eq] at h
  exact isAlbanese_of_comp_hom_inv (avTowerOver K L 𝒥.J) h

end AbelJacobi

/-! ### Two abelian schemes with the same Albanese generic fibre -/

section Neron

variable {F : Type} [Field F] {R : ValuationSubring F} [IsDiscreteValuationRing R]

/-- **Abelian schemes whose generic fibres are Albanese varieties of the same curve are
isomorphic, compatibly with the Abel maps.** Let `a : 𝒳 → 𝒥` and `f : 𝒳 → 𝒜` be morphisms from a
smooth scheme to abelian schemes over a discrete valuation ring `R` whose generic fibres are, up
to translation, Albanese maps at the same point. The generic fibres of `𝒥` and `𝒜` are isomorphic
compatibly with `a` and `f`, by uniqueness of Albanese varieties, and the Néron mapping property
(`Standard.surjective_genericFibre_map_of_abelianScheme`) extends this isomorphism over `R`. -/
theorem exists_iso_comp_eq_of_isAlbanese {𝒳 𝒥 𝒜 : Over (Spec (.of R))} [Smooth 𝒳.hom]
    [GrpObj 𝒥] [IsCommMonObj 𝒥] [IsProper 𝒥.hom] [Smooth 𝒥.hom] [GeometricallyConnected 𝒥.hom]
    [GrpObj 𝒜] [IsCommMonObj 𝒜] [IsProper 𝒜.hom] [Smooth 𝒜.hom] [GeometricallyConnected 𝒜.hom]
    (a : 𝒳 ⟶ 𝒥) (f : 𝒳 ⟶ 𝒜) {P Q : AbelianVariety F} (i : (genericFibre R).obj 𝒥 ≅ P.toOver)
    (j : (genericFibre R).obj 𝒜 ≅ Q.toOver) (x : 𝟙_ _ ⟶ (genericFibre R).obj 𝒳)
    (ha : AbelianVariety.IsAlbanese x (((genericFibre R).map a ≫ i.hom) /
      (toUnit _ ≫ x ≫ (genericFibre R).map a ≫ i.hom)))
    {g : (genericFibre R).obj 𝒳 ⟶ Q.toOver} (hg : (genericFibre R).map f ≫ j.hom = g)
    (hf : AbelianVariety.IsAlbanese x (g / (toUnit _ ≫ x ≫ g))) :
    ∃ Φ : 𝒥 ≅ 𝒜, a ≫ Φ.hom = f := by
  subst hg
  let θ := ha.uniqueUpToIso hf
  have hθ := ha.comp_uniqueUpToIso_hom hf
  let φK : (genericFibre R).obj 𝒥 ≅ (genericFibre R).obj 𝒜 :=
    i ≪≫ (GrpObj.mulRight (x ≫ (genericFibre R).map a ≫ i.hom)).symm ≪≫
      AbelianVariety.isoToOver θ ≪≫ GrpObj.mulRight (x ≫ (genericFibre R).map f ≫ j.hom) ≪≫
        j.symm
  have hφK : (genericFibre R).map a ≫ φK.hom = (genericFibre R).map f := by
    change (genericFibre R).map a ≫ i.hom ≫
      (GrpObj.mulRight (x ≫ (genericFibre R).map a ≫ i.hom)).inv ≫
        (AbelianVariety.isoToOver θ).hom ≫
          (GrpObj.mulRight (x ≫ (genericFibre R).map f ≫ j.hom)).hom ≫ j.inv = _
    rw [← Category.assoc ((genericFibre R).map a), ← Category.assoc _ (GrpObj.mulRight _).inv,
      comp_mulRight_inv, ← Category.assoc _ (AbelianVariety.isoToOver θ).hom,
      AbelianVariety.isoToOver_hom, hθ, ← Category.assoc, comp_mulRight_hom, div_mul_cancel,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨φ, hφ⟩ := Standard.surjective_genericFibre_map_of_abelianScheme 𝒥 𝒜 φK.hom
  obtain ⟨ψ, hψ⟩ := Standard.surjective_genericFibre_map_of_abelianScheme 𝒜 𝒥 φK.inv
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective (K := F)
    rw [Functor.map_comp, hφ, hψ, φK.hom_inv_id, CategoryTheory.Functor.map_id]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective (K := F)
    rw [Functor.map_comp, hφ, hψ, φK.inv_hom_id, CategoryTheory.Functor.map_id]
  refine ⟨⟨φ, ψ, hφψ, hψφ⟩, ?_⟩
  apply OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective (K := F)
  rw [Functor.map_comp, hφ, hφK]

/-- `exists_iso_comp_eq_of_isAlbanese` when the generic fibre of `f` is, up to isomorphisms
`j₁, j₂, j₃` and `c₁, c₂`, the base change of an Albanese map `b` over a subfield `K`. Stated for
abstract objects and with the isomorphisms in pieces: for concrete ones the kernel times out
unfolding the composite isomorphisms. -/
theorem exists_iso_comp_eq_of_isAlbanese_baseChange {K : Type} [Field K] [Algebra K F]
    {𝒳 𝒥 𝒜 : Over (Spec (.of R))} [Smooth 𝒳.hom]
    [GrpObj 𝒥] [IsCommMonObj 𝒥] [IsProper 𝒥.hom] [Smooth 𝒥.hom] [GeometricallyConnected 𝒥.hom]
    [GrpObj 𝒜] [IsCommMonObj 𝒜] [IsProper 𝒜.hom] [Smooth 𝒜.hom] [GeometricallyConnected 𝒜.hom]
    (a : 𝒳 ⟶ 𝒥) (f : 𝒳 ⟶ 𝒜) {P : AbelianVariety F} (i : (genericFibre R).obj 𝒥 ≅ P.toOver)
    {A : AbelianVariety K} {V W W' Y : Over (Spec (.of K))} (b : Y ⟶ A.toOver)
    (c₁ : (genericFibre R).obj 𝒳 ≅ (baseChangeOver K F).obj V) (c₂ : V ≅ Y)
    (j₁ : (genericFibre R).obj 𝒜 ≅ (baseChangeOver K F).obj W) (j₂ : W ≅ W')
    (j₃ : A.toOver ≅ W')
    (hg : (genericFibre R).map f ≫ j₁.hom ≫ (baseChangeOver K F).map (j₂.hom ≫ j₃.inv) =
      c₁.hom ≫ (baseChangeOver K F).map c₂.hom ≫ (baseChangeOver K F).map b)
    {y : 𝟙_ _ ⟶ (baseChangeOver K F).obj Y}
    (hb : AbelianVariety.IsAlbanese (J := A.baseChange F) y ((baseChangeOver K F).map b))
    (ha : ∀ x₀, AbelianVariety.IsAlbanese x₀ (((genericFibre R).map a ≫ i.hom) /
      (toUnit _ ≫ x₀ ≫ (genericFibre R).map a ≫ i.hom))) :
    ∃ Φ : 𝒥 ≅ 𝒜, a ≫ Φ.hom = f := by
  let c := c₁ ≪≫ (baseChangeOver K F).mapIso c₂
  have hg' : (genericFibre R).map f ≫
      (j₁ ≪≫ (baseChangeOver K F).mapIso (j₂ ≪≫ j₃.symm)).hom =
        c.hom ≫ (baseChangeOver K F).map b := by
    simpa only [c, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc] using hg
  exact exists_iso_comp_eq_of_isAlbanese (Q := A.baseChange F) a f i _ _ (ha (y ≫ c.inv)) hg'
    (isAlbanese_translate_self (isAlbanese_iso_comp_inv c hb))

end Neron

/-! ### Descent along a residue field extension -/

section DescentGeneric

variable {κ κ' : Type} [Field κ] [Field κ'] [Algebra κ κ'] [IsGalois κ κ'] {S S' : Scheme}

/-- **The Albanese property of a special fibre descends along a Galois residue extension.**
Let `p : S' → S` lift `Spec κ' → Spec κ` through the points `q`, `q'`, with `κ' / κ` Galois, and
let `a : 𝒳_{S'} → 𝒥'` become `f_{S'}` after an isomorphism `𝒥' ≅ 𝒜_{S'}`. If the fibre of `a` at
`q'` is, after translation, an Albanese map at every point, then so is the fibre of `f` at `q`:
base change to `κ'` carries it to the fibre of `a` (`pullbackSquareIso`), and the Albanese
property descends (`isAlbanese_of_baseChange`).

The residue fields appear here only as fields, and the fibre functors as `C`, `C'` equal to the
pullbacks, so that callers pass `closedFibre` unchanged: stated for `κ(O)`, `κ(O')` and with
mixed spellings of the functors, the kernel times out reconciling them. -/
theorem isAlbanese_of_baseChange_square (p : S' ⟶ S) (q : Spec (.of κ) ⟶ S)
    (q' : Spec (.of κ') ⟶ S') (hsq : q' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap κ κ')) ≫ q)
    {C : Over S ⥤ Over (Spec (.of κ))} {C' : Over S' ⥤ Over (Spec (.of κ'))}
    (hC : C = Over.pullback q) (hC' : C' = Over.pullback q')
    {𝒳 𝒜 : Over S} [QuasiCompact (C.obj 𝒳).hom] [QuasiSeparated (C.obj 𝒳).hom] (f : 𝒳 ⟶ 𝒜)
    {𝒥' : Over S'} (a : (Over.pullback p).obj 𝒳 ⟶ 𝒥') (Φ : 𝒥' ≅ (Over.pullback p).obj 𝒜)
    (hΦ : a ≫ Φ.hom = (Over.pullback p).map f) {P₀' : AbelianVariety κ'}
    (i₀' : C'.obj 𝒥' ≅ P₀'.toOver)
    (hspec : ∀ x₀, AbelianVariety.IsAlbanese x₀ ((C'.map a ≫ i₀'.hom) /
      (toUnit _ ≫ x₀ ≫ C'.map a ≫ i₀'.hom)))
    {P₀ : AbelianVariety κ} (i₀ : C.obj 𝒜 ≅ P₀.toOver) (y₀ : 𝟙_ _ ⟶ C.obj 𝒳) :
    AbelianVariety.IsAlbanese y₀ ((C.map f ≫ i₀.hom) / (toUnit _ ≫ y₀ ≫ C.map f ≫ i₀.hom)) := by
  subst hC hC'
  apply isAlbanese_of_baseChange (L := κ')
  rw [baseChange_map_translate]
  let Qc := pullbackSquareIso hsq 𝒳
  let Qj := pullbackSquareIso hsq 𝒜
  let u := i₀'.symm ≪≫ (Over.pullback q').mapIso Φ ≪≫ Qj ≪≫
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap κ κ')))).mapIso i₀
  have hu : u.hom = i₀'.inv ≫ (Over.pullback q').map Φ.hom ≫ Qj.hom ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap κ κ')))).map i₀.hom := rfl
  have h := pullbackSquareIso_naturality hsq f
  have hmap : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap κ κ')))).map
      ((Over.pullback q).map f ≫ i₀.hom) =
        Qc.inv ≫ ((Over.pullback q').map a ≫ i₀'.hom) ≫ u.hom := by
    refine (Iso.eq_inv_comp Qc).mpr ?_
    have ha : (Over.pullback q').map a ≫ (Over.pullback q').map Φ.hom =
        (Over.pullback q').map ((Over.pullback p).map f) := by
      rw [← Functor.map_comp, hΦ]
    rw [hu]
    exact comp_eq_comp_inv_comp_of_squares i₀' (Functor.map_comp _ _ _) ha h
  rw [hmap]
  refine isAlbanese_translate_inv_comp Qc rfl ?_
  exact isAlbanese_translate_comp_iso (J' := P₀.baseChange κ') u (hspec _)

end DescentGeneric


/-! ### The special fibre through the inertia field -/

section Residue

open SmoothProjCurve.GoodModel (comapRingHom)
open SAVGoodModel (residueFieldMap)

/-- For an algebraic extension `L / K` and a valuation ring `W` of `L` over `O`, the residue
field extension `κ(W) / κ(O)` is algebraic. -/
theorem isAlgebraic_residueFieldMap {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {O : ValuationSubring K} {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = O) :
    letI := (residueFieldMap (algebraMap K L) hW).toAlgebra
    Algebra.IsAlgebraic (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField W) := by
  subst hW
  exact Standard.isAlgebraic_residueField_comap W

end Residue

namespace LocalCover

open SmoothProjCurve.GoodModel (comapRingHom spec_map_comp_comapRingHom)
open SAVGoodModel (residueFieldMap residueFieldMap_residue)

variable {k : Type} [Field k] {O : ValuationSubring k} {X : SmoothProjCurve k}
  (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

local notation "κ" => IsLocalRing.ResidueField O

variable (O) in
/-- The special fibre of an abelian scheme over `O`, as an abelian variety over `κ`. -/
@[simps toOver]
def closedFibreAbelianVariety (𝒜 : Over (Spec (.of O))) [GrpObj 𝒜] [IsProper 𝒜.hom]
    [Smooth 𝒜.hom] [GeometricallyConnected 𝒜.hom] : AbelianVariety κ where
  toOver := (closedFibre O).obj 𝒜
  grpObj := Functor.grpObjObj
  isProper := inferInstanceAs (IsProper (pullback.snd 𝒜.hom _))
  geometricallyIntegral := geometricallyIntegral_of_smooth_connected (pullback.snd 𝒜.hom _)

/-- On the generic fibre the Abel map of good models is the Abel embedding, up to the
identifications of `𝒢.curve.generic`, `𝒢.jac.generic`. -/
theorem GoodModels.genericFibre_abel_comp (𝒢 : GoodModels 𝒥 z O) :
    (genericFibre O).map 𝒢.abel ≫ 𝒢.jac.generic.hom ≫ (jacSelfIso 𝒥).inv =
      𝒢.curve.generic.hom ≫ (curveSelfIso (X := X)).inv ≫ abelEmbedding 𝒥 z := by
  rw [← Category.assoc, 𝒢.abel_generic]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `genericFibre_abel_comp` after base change to `T`. -/
theorem GoodModels.baseChange_genericFibre_abel_comp (𝒢 : GoodModels 𝒥 z O) (T : Type) [Field T]
    [Algebra k T] :
    (baseChangeOver k T).map ((genericFibre O).map 𝒢.abel) ≫
        (baseChangeOver k T).map (𝒢.jac.generic.hom ≫ (jacSelfIso 𝒥).inv) =
      (baseChangeOver k T).map 𝒢.curve.generic.hom ≫
        (baseChangeOver k T).map ((curveSelfIso (X := X)).inv ≫ 𝒥.abelJacobi k z) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ 𝒢.genericFibre_abel_comp

/-- The generic fibre of `𝒢.abel ×_O O'` agrees with the base change of the Abel embedding. -/
theorem GoodModels.genericFibre_abel_baseChange_aux {T : Type} [Field T] [Algebra k T]
    {O' : ValuationSubring T} (ρ : O →+* O')
    (hsqT : Spec.map (CommRingCat.ofHom (algebraMap O' T)) ≫ Spec.map (CommRingCat.ofHom ρ) =
      Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ Spec.map (CommRingCat.ofHom (algebraMap O k)))
    (𝒢 : GoodModels 𝒥 z O) :
    (genericFibre O').map ((Over.pullback (Spec.map (CommRingCat.ofHom ρ))).map 𝒢.abel) ≫
        (pullbackSquareIsoOfEq (F₁ := genericFibre O')
          (G₁ := Over.pullback (Spec.map (CommRingCat.ofHom ρ))) (F₂ := baseChangeOver k T)
          (G₂ := genericFibre O) rfl rfl rfl rfl hsqT 𝒢.jac.sch).hom ≫
        (baseChangeOver k T).map (𝒢.jac.generic.hom ≫ (jacSelfIso 𝒥).inv) =
      (pullbackSquareIsoOfEq (F₁ := genericFibre O')
          (G₁ := Over.pullback (Spec.map (CommRingCat.ofHom ρ))) (F₂ := baseChangeOver k T)
          (G₂ := genericFibre O) rfl rfl rfl rfl hsqT 𝒢.curve.sch).hom ≫
        (baseChangeOver k T).map 𝒢.curve.generic.hom ≫
        (baseChangeOver k T).map ((curveSelfIso (X := X)).inv ≫ 𝒥.abelJacobi k z) := by
  rw [reassoc_of% (pullbackSquareIsoOfEq_naturality (F₁ := genericFibre O')
      (G₁ := Over.pullback (Spec.map (CommRingCat.ofHom ρ))) (F₂ := baseChangeOver k T)
      (G₂ := genericFibre O) rfl rfl rfl rfl hsqT 𝒢.abel),
    𝒢.baseChange_genericFibre_abel_comp 𝒥 z T]

/-- **Over a henselian base change, `𝒜` is the relative Jacobian.** Let `ρ : O → O'` be a map
to a discrete valuation ring of a field `T ⊇ k`, and `a : 𝒳_{O'} → 𝒥𝒳` a morphism to an abelian
scheme whose generic fibre is, after translation, an Albanese map at every point. Then `𝒥𝒳 ≅ 𝒜_{O'}`
compatibly with `a` and the Abel map: on generic fibres the Abel map of `𝒜_T` is the Abel–Jacobi
map of `X_T` (`abelJacobi_baseChange_eq`), and `exists_iso_comp_eq_of_isAlbanese` applies. -/
theorem GoodModels.exists_baseChange_iso {T : Type} [Field T] [Algebra k T]
    {O' : ValuationSubring T} [IsDiscreteValuationRing O'] (ρ : O →+* O')
    (hsqT : Spec.map (CommRingCat.ofHom (algebraMap O' T)) ≫ Spec.map (CommRingCat.ofHom ρ) =
      Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ Spec.map (CommRingCat.ofHom (algebraMap O k)))
    (𝒢 : GoodModels 𝒥 z O) {𝒥𝒳 : Over (Spec (.of O'))} [GrpObj 𝒥𝒳] [IsCommMonObj 𝒥𝒳]
    [IsProper 𝒥𝒳.hom] [Smooth 𝒥𝒳.hom] [GeometricallyConnected 𝒥𝒳.hom]
    (a : (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒢.curve.sch ⟶ 𝒥𝒳)
    {P : AbelianVariety T} (i : (genericFibre O').obj 𝒥𝒳 ≅ P.toOver)
    (hgen : ∀ x₀, AbelianVariety.IsAlbanese x₀ (((genericFibre O').map a ≫ i.hom) /
      (toUnit _ ≫ x₀ ≫ (genericFibre O').map a ≫ i.hom))) :
    ∃ Φ : 𝒥𝒳 ≅ (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒢.jac.sch,
      a ≫ Φ.hom = (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).map 𝒢.abel := by
  have : Smooth ((Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒢.curve.sch).hom :=
    inferInstanceAs (Smooth (pullback.snd _ _))
  have : IsProper ((Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒢.jac.sch).hom :=
    inferInstanceAs (IsProper (pullback.snd _ _))
  have : Smooth ((Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒢.jac.sch).hom :=
    inferInstanceAs (Smooth (pullback.snd _ _))
  have : GeometricallyConnected
      ((Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒢.jac.sch).hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd _ _))
  let : GrpObj ((Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒢.jac.sch) :=
    Functor.grpObjObj
  have : IsCommMonObj ((Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒢.jac.sch) :=
    Functor.isCommMonObj_obj
  exact exists_iso_comp_eq_of_isAlbanese_baseChange a _ i _ _ _ _ _ _
    (𝒢.genericFibre_abel_baseChange_aux 𝒥 z ρ hsqT)
    (isAlbanese_baseChange_abelJacobi 𝒥 z (L := T)) hgen

/-- **On the special fibre the Abel map of good models is, after translation, an Albanese map**
at every rational point, when the residue field is perfect. See the module docstring for the
proof, through the valuation ring of the inertia field. -/
theorem GoodModels.isAlbanese_closedFibre [IsDiscreteValuationRing O] [PerfectField κ]
    (𝒢 : GoodModels 𝒥 z O) {P₀ : AbelianVariety κ}
    (i₀ : (closedFibre O).obj 𝒢.jac.sch ≅ P₀.toOver)
    (y₀ : 𝟙_ _ ⟶ (closedFibre O).obj 𝒢.curve.sch) :
    AbelianVariety.IsAlbanese y₀ (((closedFibre O).map 𝒢.abel ≫ i₀.hom) /
      (toUnit _ ≫ y₀ ≫ (closedFibre O).map 𝒢.abel ≫ i₀.hom)) := by
  -- the valuation ring `O' = W ∩ T` of the inertia field `T`
  obtain ⟨W, hW⟩ := OAI.RingTheory.LogValuation.exists_subring_extension O
    (algebraMap k (AlgebraicClosure k))
  let T := Standard.inertiaField k W
  have : PerfectField (IsLocalRing.ResidueField (W.comap (algebraMap k (AlgebraicClosure k)))) := by
    rw [hW]; infer_instance
  have : IsDiscreteValuationRing (W.comap (algebraMap k (AlgebraicClosure k))) := hW ▸ ‹_›
  have := Standard.isDiscreteValuationRing_inertiaField k W
  obtain ⟨_, _⟩ := Standard.henselianLocalRing_inertiaField k W
  have := Standard.isAlgClosed_residueField_inertiaField k W
  let O' := W.comap (algebraMap T (AlgebraicClosure k))
  have hT : O'.comap (algebraMap k T) = O := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hW]
  let ιO := comapRingHom (algebraMap k T) hT
  -- the good models over `O'`; functors are not bound by `let` (see `genericFibre_abel_baseChange`)
  have hsqT := spec_map_comp_comapRingHom (algebraMap k T) hT
  -- `X_T` and `𝒳 ×_O O'` as structure literals, so that the kernel reduces their projections
  let XT : SmoothProjCurve T :=
    { toOver := (baseChangeOver k T).obj X.toOver
      smooth := inferInstanceAs
        (Smooth (pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k T)))))
      proper := inferInstanceAs
        (IsProper (pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k T)))))
      geometricallyIntegral := inferInstanceAs (GeometricallyIntegral
        (pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k T)))))
      dim_eq_one := (TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field
        X.toOver.hom).trans X.dim_eq_one }
  let 𝒳' : XT.GoodModel O' :=
    { sch := (Over.pullback (Spec.map (CommRingCat.ofHom ιO))).obj 𝒢.curve.sch
      proper := inferInstanceAs
        (IsProper (pullback.snd 𝒢.curve.sch.hom (Spec.map (CommRingCat.ofHom ιO))))
      smooth := inferInstanceAs
        (Smooth (pullback.snd 𝒢.curve.sch.hom (Spec.map (CommRingCat.ofHom ιO))))
      geometricallyConnected := inferInstanceAs
        (GeometricallyConnected (pullback.snd 𝒢.curve.sch.hom (Spec.map (CommRingCat.ofHom ιO))))
      generic := pullbackSquareIsoOfEq (F₁ := genericFibre O')
          (G₁ := Over.pullback (Spec.map (CommRingCat.ofHom ιO))) (F₂ := baseChangeOver k T)
          (G₂ := genericFibre O) rfl rfl rfl rfl hsqT 𝒢.curve.sch ≪≫
        (baseChangeOver k T).mapIso 𝒢.curve.generic }
  -- the base point over `T`
  obtain ⟨𝒥𝒳, _, _, _, _, _, a, P, i, P₀', i₀', hgen, hspec⟩ :=
    𝒳'.exists_relativeJacobian_of_henselian (Functor.LaxMonoidal.ε (baseChangeOver k T) ≫
      (baseChangeOver k T).map (z ≫ (curveSelfIso (X := X)).hom))
  -- the Néron property identifies `𝒥𝒳` with `𝒜_{O'}`
  obtain ⟨Φ, hΦ⟩ := 𝒢.exists_baseChange_iso 𝒥 z ιO hsqT a i hgen
  -- the residue field `κ'` of `O'` is an algebraic closure of `κ`, and Galois over it
  let κ' := IsLocalRing.ResidueField O'
  let : Algebra κ κ' := (residueFieldMap (algebraMap k T) hT).toAlgebra
  have : Algebra.IsAlgebraic κ κ' := isAlgebraic_residueFieldMap hT
  have : IsAlgClosure κ κ' := ⟨inferInstance, inferInstance⟩
  have : Algebra.IsSeparable κ κ' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois κ κ' := ⟨⟩
  -- the special fibre over `O'` is the base change to `κ'` of the special fibre over `O`
  have hsq : Spec.map (CommRingCat.ofHom (algebraMap O' κ')) ≫ Spec.map (CommRingCat.ofHom ιO) =
      Spec.map (CommRingCat.ofHom (algebraMap κ κ')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ κ)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
      (RingHom.ext fun x ↦ (residueFieldMap_residue (algebraMap k T) hT x).symm)
  have : QuasiCompact ((closedFibre O).obj 𝒢.curve.sch).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd _ _))
  have : QuasiSeparated ((closedFibre O).obj 𝒢.curve.sch).hom :=
    inferInstanceAs (QuasiSeparated (pullback.snd _ _))
  exact isAlbanese_of_baseChange_square _ _ _ hsq (C := closedFibre O) (C' := closedFibre O') rfl
    rfl 𝒢.abel a Φ hΦ i₀' hspec i₀ y₀

end LocalCover

end SectionConjecture
