import SectionConjecture.Standard.PicardDescent

/-!
# Compatibility of rigidified Picard families with extension of scalars

The identity sections of the descended Picard scheme give compatible classes over
the descent cover. A choice of compatible base points lifts this equality of
classes to equality of line families.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

namespace SectionConjecture.JacobianExistence

variable {k K L L' : Type} [Field k] [Field K] [Field L] [Field L']
private lemma cls_twist {i : Sp K ⟶ Sp k} {j : Sp L ⟶ Sp k}
    {X : SchFT k} {Y : SchFT L} (d : SFT.Cart j Y X) {T : Over (Sp L)} (M : T.left.Pic) :
    cls d i T (twist Y M) = 0 := by
  let π : down j T ⨯ Over.mk i ⟶ down j T := prod.fst
  change Tw.mk X _ (specializeLine X π ((promote d T).symm (twist Y M))) = 0
  rw [← promote_twist d T M, AddEquiv.symm_apply_apply, specialize_twist]
  exact (Tw.mk_eq.mpr ⟨π.left.picMap M, (zero_add _).symm⟩).trans (map_zero _)

/-- The descended class determines the representative normalized at a given
rational point. The change is the twist by the old class at that point. -/
theorem eq_normalize_of_cls_eq {i : Sp K ⟶ Sp k} {j : Sp L ⟶ Sp k}
    {X : SchFT k} {Y : SchFT L} (d : SFT.Cart j Y X) [IsProjective Y.π]
    [Smooth Y.π] [ConnectedSpace Y.X] {T : Over (Sp L)} {P P' : Lines Y T}
    {y : star L ⟶ Y} (hy : Based Y y P') (h : cls d i T P' = cls d i T P) :
    ∃ M : T.left.Pic, P' = P - twist Y M := by
  refine ⟨atBase y P, ?_⟩
  rw [← PicCore.normalize_apply]
  apply cls_inj (i := i) d hy (based_normalize y P)
  rw [h, PicCore.normalize_apply, map_sub, cls_twist, sub_zero]

variable {j : Sp L ⟶ Sp k} {g : Sp L' ⟶ Sp L} {j' : Sp L' ⟶ Sp k}
variable {X : SchFT k} {Y : SchFT L} {Y' : SchFT L'}

/-- The two ways of restricting a parameter scheme along a composite base map. -/
def downCompIso (hgj : g ≫ j = j') (T' : Over (Sp L')) :
    down j' T' ≅ down j (down g T') :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 T'.left ≫ (T'.hom ≫ g) ≫ j = T'.hom ≫ j'
    rw [Category.id_comp, Category.assoc, hgj])

@[simp]
lemma downCompIso_hom_left (hgj : g ≫ j = j') (T' : Over (Sp L')) :
    (downCompIso hgj T').hom.left = 𝟙 T'.left := rfl

private lemma cls_mk (d : SFT.Cart j Y X) (i : Sp K ⟶ Sp k) (T : Over (Sp L))
    (N : Lines Y T) :
    cls d i T N = Tw.mk X (down j T ⨯ Over.mk i)
      (specializeLine X (prod.fst : down j T ⨯ Over.mk i ⟶ down j T) ((promote d T).symm N)) :=
  rfl

variable (hgj : g ≫ j = j') (d : SFT.Cart j Y X) (d' : SFT.Cart j' Y' X)
  (c : SFT.Cart g Y' Y) (hc : c.hom ≫ d.hom = d'.hom)

include hc

/-- Interpreting a line family over successive larger fields agrees with interpreting it
over the composite extension. -/
lemma promote_specialize_downComp (T' : Over (Sp L')) (N : Lines X (down j (down g T'))) :
    promote d' T' (specializeLine X (downCompIso hgj T').hom N) =
      promote c T' (promote d (down g T') N) := by
  simp only [promote_apply, specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · simp only [Category.assoc, changeParam_fst, promoteIso_fst, promoteIso_fst_assoc]
    rw [hc]
  · simp only [Category.assoc, changeParam_snd, promoteIso_snd, promoteIso_snd_assoc,
      downCompIso_hom_left]
    exact Category.comp_id _

/-- The descended twist class is preserved under change of ground field. -/
lemma cls_promote (i : Sp K ⟶ Sp k) (T' : Over (Sp L')) (N : Lines Y (down g T')) :
    cls d' i T' (promote c T' N) =
      Tw.pull X (prod.map (downCompIso hgj T').hom (𝟙 _)) (cls d i (down g T') N) := by
  have he : (promote d' T').symm (promote c T' N) =
      specializeLine X (downCompIso hgj T').hom ((promote d (down g T')).symm N) := by
    apply (promote d' T').injective
    rw [AddEquiv.apply_symm_apply, promote_specialize_downComp hgj d d' c hc,
      AddEquiv.apply_symm_apply]
  rw [cls_mk, cls_mk, he, Tw.pull_mk, specializeLine_specializeLine,
    specializeLine_specializeLine, prod.map_fst]

/-- The composite comparison also allows an arbitrary map of parameter schemes over
the base extension. -/
lemma cls_promote_specialize (i : Sp K ⟶ Sp k) {T' : Over (Sp L')} {T : Over (Sp L)}
    (f : down g T' ⟶ T) (N : Lines Y T) :
    cls d' i T' (promote c T' (specializeLine Y f N)) =
      Tw.pull X (prod.map ((downCompIso hgj T').hom ≫ downMap j f) (𝟙 _)) (cls d i T N) := by
  rw [cls_promote hgj d d' c hc, cls_nat, Tw.pull_pull, prod.map_map, Category.id_comp]

/-- Base change of both factors of a line family induces pullback of its descended twist class. -/
lemma cls_baseLine (i : Sp K ⟶ Sp k) {Z : SchFT L} {Z' : SchFT L'}
    (a : SFT.Cart g Z' Z) (N : Lines Y (PicCore.over Z)) :
    cls d' i (PicCore.over Z') (baseLine c a N) =
      Tw.pull X (prod.map ((downCompIso hgj (PicCore.over Z')).hom ≫ downMap j (cartParam a)) (𝟙 _))
        (cls d i (PicCore.over Z) N) := by
  rw [baseLine_eq, cls_promote_specialize hgj d d' c hc]

include hgj in
/-- Two families based at compatible points agree under base change when they
realize the fixed descended Picard classes of the identity sections. -/
lemma based_family_baseChange (i : Sp K ⟶ Sp k)
    [Smooth X.π] [GeometricallyConnected X.π] [IsProjective Y'.π]
    {E : AGp (Sp k)} {E₁ : AGp (Sp L)} {E₂ : AGp (Sp L')}
    (eE : ∀ T : Over (Sp k), Sec E T.hom ≃+ Desc X i T)
    (hE : ∀ {T U : Over (Sp k)} (f : T ⟶ U) (s : Sec E U.hom),
      Tw.pull X (prod.map f (𝟙 _)) (eE U s).val =
        (eE T (Sec.pull f.left (Over.w f) s)).val)
    (e : AGp.Cart j E₁ E) (e' : AGp.Cart j' E₂ E) (r : AGp.Cart g E₂ E₁)
    (hr : r.alg.hom ≫ e.alg.hom = e'.alg.hom)
    {x : star L ⟶ Y} {x' : star L' ⟶ Y'}
    (hx : x'.hom ≫ c.hom = g ≫ x.hom)
    {P : Lines Y (PicCore.over E₁.alg)} {P' : Lines Y' (PicCore.over E₂.alg)}
    (b : Based Y x P) (b' : Based Y' x' P')
    (hP : cls d i (PicCore.over E₁.alg) P =
      (eE (down j (PicCore.over E₁.alg)) (Sec.cart e rfl (Sec.identity E₁))).val)
    (hP' : cls d' i (PicCore.over E₂.alg) P' =
      (eE (down j' (PicCore.over E₂.alg)) (Sec.cart e' rfl (Sec.identity E₂))).val) :
    P' = (c.prod r.alg).hom.picMap P := by
  have : Smooth Y'.π := MorphismProperty.of_isPullback (P := @Smooth) d'.pb inferInstance
  have : GeometricallyConnected Y'.π :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) d'.pb inferInstance
  have : ConnectedSpace Y'.X := GeometricallyConnected.connectedSpace_of_subsingleton Y'.π
  change P' = baseLine c r.alg P
  have hb : Based Y' x' (baseLine c r.alg P) := by
    rw [baseLine_eq]
    exact (based_promote hx _).2 (b.specialize (cartParam r.alg))
  apply cls_inj (i := i) d' b' hb
  let T := down j (PicCore.over E₁.alg)
  let T' := down j' (PicCore.over E₂.alg)
  let f : T' ⟶ T := (downCompIso hgj (PicCore.over E₂.alg)).hom ≫ downMap j (cartParam r.alg)
  have hf : f.left = r.alg.hom := by
    rw [show f.left = (𝟙 _) ≫ r.alg.hom from rfl, Category.id_comp]
  have hsec : Sec.pull f.left (Over.w f) (Sec.cart e rfl (Sec.identity E₁)) =
      Sec.cart e' rfl (Sec.identity E₂) := by
    apply Sec.ext
    simp only [Sec.pull_hom, Sec.cart_hom, Sec.identity_hom, hf]
    exact (congrArg (fun z : E₁.alg.X ⟶ E.alg.X ↦ r.alg.hom ≫ z) (Category.id_comp _)).trans
      (hr.trans (Category.id_comp _).symm)
  rw [hP', cls_baseLine hgj d d' c hc, hP]
  exact ((hE f _).trans (congrArg (fun s : Sec E T'.hom ↦ (eE T' s).val) hsec)).symm

end SectionConjecture.JacobianExistence
