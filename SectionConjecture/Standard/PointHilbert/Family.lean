import SectionConjecture.Standard.PointHilbert.GlueIdeal
import SectionConjecture.Standard.PointHilbert.OverGluing
import SectionConjecture.Standard.RelativePicFunctor
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Families of finite closed subschemes of degree `g`

For a separated finite-type scheme `𝒳` over `S` and `g : ℕ`, the presheaf on `S`-schemes that sends
`T` to the set of closed subschemes of `𝒳 ×_S T` that are finite, flat and of finite presentation
over `T`, of rank `g` (`PointHilbert.IsFam`): the Hilbert functor of `𝒳` over `S` for the constant
Hilbert polynomial `g`. Closed subschemes are given by their ideal sheaves
(`PointHilbert.famFunctor`). Such families glue along open covers of `T` (`PointHilbert.glues`).
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open SectionConjecture.RelPic (changeParam changeParam_fst changeParam_snd)

namespace SectionConjecture.PointHilbert

variable {S : Scheme.{0}} (𝒳 : SFT S)

/-- The base change square of a map of parameter schemes. -/
lemma isPullback_changeParam {T U : Over S} (f : T ⟶ U) :
    IsPullback (changeParam 𝒳 f) (pullback.snd 𝒳.π T.hom) (pullback.snd 𝒳.π U.hom) f.left := by
  refine IsPullback.of_right ?_ (changeParam_snd 𝒳 f) (IsPullback.of_hasPullback 𝒳.π U.hom)
  simpa only [changeParam_fst, Over.w] using IsPullback.of_hasPullback 𝒳.π T.hom

instance {T U : Over S} (f : T ⟶ U) [IsOpenImmersion f.left] :
    IsOpenImmersion (changeParam 𝒳 f) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_changeParam 𝒳 f).flip
    inferInstance

lemma changeParam_comp {T U V : Over S} (f : T ⟶ U) (g : U ⟶ V) :
    changeParam 𝒳 (f ≫ g) = changeParam 𝒳 f ≫ changeParam 𝒳 g :=
  pullback.hom_ext (by simp) (by simp [Category.assoc])

lemma changeParam_id (T : Over S) : changeParam 𝒳 (𝟙 T) = 𝟙 _ :=
  pullback.hom_ext (by simp) (by simp)

/-- `i : Z → 𝒳 ×_S T` is a closed subscheme, finite, flat and of finite presentation over `T`, of
rank `g`. -/
structure IsFam (g : ℕ) {T : Over S} {Z : Scheme.{0}} (i : Z ⟶ pullback 𝒳.π T.hom) : Prop where
  closed : IsClosedImmersion i
  flat : Flat (i ≫ pullback.snd 𝒳.π T.hom)
  finite : IsFinite (i ≫ pullback.snd 𝒳.π T.hom)
  lofp : LocallyOfFinitePresentation (i ≫ pullback.snd 𝒳.π T.hom)
  rank (t : T.left) : (i ≫ pullback.snd 𝒳.π T.hom).finrank t = g

variable {𝒳} {g : ℕ}

lemma isPullback_total {T U : Over S} (f : T ⟶ U) {Z Z' : Scheme.{0}}
    {i : Z ⟶ pullback 𝒳.π U.hom} {j : Z' ⟶ pullback 𝒳.π T.hom} {k : Z' ⟶ Z}
    (sq : IsPullback j k (changeParam 𝒳 f) i) :
    IsPullback k (j ≫ pullback.snd 𝒳.π T.hom) (i ≫ pullback.snd 𝒳.π U.hom) f.left :=
  (sq.paste_horiz (isPullback_changeParam 𝒳 f).flip).flip

/-- Families pull back. -/
lemma IsFam.of_isPullback {T U : Over S} {f : T ⟶ U} {Z Z' : Scheme.{0}}
    {i : Z ⟶ pullback 𝒳.π U.hom} (hi : IsFam 𝒳 g i) {j : Z' ⟶ pullback 𝒳.π T.hom} {k : Z' ⟶ Z}
    (sq : IsPullback j k (changeParam 𝒳 f) i) : IsFam 𝒳 g j := by
  have := hi.flat
  have := hi.finite
  exact ⟨MorphismProperty.of_isPullback sq.flip hi.closed,
    MorphismProperty.of_isPullback (isPullback_total f sq) hi.flat,
    MorphismProperty.of_isPullback (isPullback_total f sq) hi.finite,
    MorphismProperty.of_isPullback (isPullback_total f sq) hi.lofp,
    fun t ↦ (Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_total f sq) t).trans
      (hi.rank _)⟩

/-- The square of a pulled back ideal sheaf. -/
lemma isPullback_comap {X Y : Scheme.{0}} (a : X ⟶ Y) (I : Y.IdealSheafData) :
    ∃ k, IsPullback (I.comap a).subschemeι k a I.subschemeι := by
  refine ⟨(I.comapIso a).hom ≫ pullback.snd a I.subschemeι, isPullback_of_isClosedImmersion _ _ _ _
    ?_ (by simp only [Scheme.IdealSheafData.ker_subschemeι])⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]

/-- Two closed immersions with the same ideal are isomorphic. -/
lemma exists_iso_of_ker_eq {X Z Z' : Scheme.{0}} (i : Z ⟶ X) (j : Z' ⟶ X) [IsClosedImmersion i]
    [IsClosedImmersion j] (h : i.ker = j.ker) : ∃ e : Z ≅ Z', e.hom ≫ j = i := by
  have := IsClosedImmersion.isIso_lift j i h.symm
  exact ⟨asIso (IsClosedImmersion.lift j i h.ge), IsClosedImmersion.lift_fac _ _ _⟩

lemma IsFam.of_iso {T : Over S} {Z Z' : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom}
    (hi : IsFam 𝒳 g i) (e : Z' ≅ Z) : IsFam 𝒳 g (e.hom ≫ i) :=
  hi.of_isPullback (f := 𝟙 T) (k := e.hom)
    (by
      rw [changeParam_id]
      exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id]⟩)

lemma isFam_ker_iff {T : Over S} {Z : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom}
    [IsClosedImmersion i] : IsFam 𝒳 g i.ker.subschemeι ↔ IsFam 𝒳 g i := by
  obtain ⟨e, he⟩ := exists_iso_of_ker_eq i i.ker.subschemeι
    (Scheme.IdealSheafData.ker_subschemeι _).symm
  constructor
  · intro h
    rw [← he]
    exact h.of_iso e
  · intro h
    rw [← (Iso.inv_comp_eq e).mpr he.symm]
    exact h.of_iso e.symm

variable (𝒳 g) in
/-- The ideal sheaves of families of degree `g` over `T`. -/
abbrev Fam (T : Over S) := {I : (pullback 𝒳.π T.hom).IdealSheafData // IsFam 𝒳 g I.subschemeι}

/-- Pull back a family. -/
def Fam.pull {T U : Over S} (f : T ⟶ U) (I : Fam 𝒳 g U) : Fam 𝒳 g T :=
  ⟨I.1.comap (changeParam 𝒳 f), I.2.of_isPullback (isPullback_comap _ I.1).choose_spec⟩

/-- The family given by a closed immersion. -/
def IsFam.toFam {T : Over S} {Z : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom} (hi : IsFam 𝒳 g i) :
    Fam 𝒳 g T :=
  ⟨i.ker, have := hi.closed; isFam_ker_iff.mpr hi⟩

/-- A cartesian square identifies the pulled back family. -/
lemma pull_toFam {T U : Over S} {f : T ⟶ U} {Z Z' : Scheme.{0}}
    {i : Z ⟶ pullback 𝒳.π U.hom} (hi : IsFam 𝒳 g i) {j : Z' ⟶ pullback 𝒳.π T.hom}
    (hj : IsFam 𝒳 g j) {k : Z' ⟶ Z} (sq : IsPullback j k (changeParam 𝒳 f) i) :
    hi.toFam.pull f = hj.toFam := by
  have := hi.closed
  exact Subtype.ext (Scheme.IdealSheafData.ker_of_closed_pullback sq).symm

variable (𝒳 g) in
/-- **The Hilbert functor of finite subschemes of degree `g`.** -/
def famFunctor : (Over S)ᵒᵖ ⥤ Type where
  obj T := Fam 𝒳 g T.unop
  map f := ↾Fam.pull f.unop
  map_id T := ConcreteCategory.hom_ext _ _ fun I ↦ Subtype.ext (by
    change I.1.comap (changeParam 𝒳 (𝟙 _)) = I.1
    rw [changeParam_id, Scheme.IdealSheafData.comap_id])
  map_comp f f' := ConcreteCategory.hom_ext _ _ fun I ↦ Subtype.ext (by
    change I.1.comap (changeParam 𝒳 (f'.unop ≫ f.unop)) = (I.1.comap _).comap _
    rw [changeParam_comp, Scheme.IdealSheafData.comap_comp])

lemma famFunctor_map {T U : Over S} (f : T ⟶ U) (I : Fam 𝒳 g U) :
    (famFunctor 𝒳 g).map f.op I = I.pull f := rfl

instance isZariskiLocalAtTarget_flat : IsZariskiLocalAtTarget @Flat :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _

instance isZariskiLocalAtTarget_lofp : IsZariskiLocalAtTarget @LocallyOfFinitePresentation :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _

set_option backward.isDefEq.respectTransparency.types false in
instance isZariskiLocalAtTarget_isFinite : IsZariskiLocalAtTarget @IsFinite := inferInstance

/-- A property local on the target can be checked on a cover by cartesian squares. -/
lemma of_cover {P : MorphismProperty Scheme.{0}} [IsZariskiLocalAtTarget P] {Z T : Scheme.{0}}
    (p : Z ⟶ T) (𝒰 : T.OpenCover) (Z' : 𝒰.I₀ → Scheme.{0}) (k : ∀ i, Z' i ⟶ Z)
    (q : ∀ i, Z' i ⟶ 𝒰.X i) (sq : ∀ i, IsPullback (k i) (q i) p (𝒰.f i)) (h : ∀ i, P (q i)) :
    P p := by
  refine IsZariskiLocalAtTarget.of_openCover 𝒰 fun i ↦ ?_
  change P (pullback.snd p (𝒰.f i))
  rw [← (sq i).isoPullback_inv_snd]
  exact (MorphismProperty.cancel_left_of_respectsIso P _ _).mpr (h i)

/-- Two maps to `𝒳 ×_S T₁` and `𝒳 ×_S T₂` that agree in `𝒳 ×_S T` come from maps of parameter
schemes. -/
lemma exists_common_param {T T₁ T₂ : Over S} (f₁ : T₁ ⟶ T) (f₂ : T₂ ⟶ T) {W : Scheme.{0}}
    (p : W ⟶ pullback 𝒳.π T₁.hom) (q : W ⟶ pullback 𝒳.π T₂.hom)
    (h : p ≫ changeParam 𝒳 f₁ = q ≫ changeParam 𝒳 f₂) :
    ∃ (R : Over S) (r : R ⟶ T₁) (r' : R ⟶ T₂) (l : W ⟶ pullback 𝒳.π R.hom),
      r.left ≫ f₁.left = r'.left ≫ f₂.left ∧ l ≫ changeParam 𝒳 r = p ∧
        l ≫ changeParam 𝒳 r' = q := by
  have h1 : (p ≫ pullback.snd _ _) ≫ f₁.left = (q ≫ pullback.snd _ _) ≫ f₂.left := by
    have h := congrArg (· ≫ pullback.snd 𝒳.π T.hom) h
    simpa only [Category.assoc, changeParam_snd] using h
  have h2 : p ≫ pullback.fst _ _ = q ≫ pullback.fst _ _ := by
    have h := congrArg (· ≫ pullback.fst 𝒳.π T.hom) h
    simpa only [Category.assoc, changeParam_fst] using h
  let R : Over S := Over.mk ((p ≫ pullback.snd _ _) ≫ T₁.hom)
  let r : R ⟶ T₁ := Over.homMk (p ≫ pullback.snd _ _) rfl
  let r' : R ⟶ T₂ := Over.homMk (q ≫ pullback.snd _ _) (by
    change _ = (p ≫ pullback.snd _ _) ≫ T₁.hom
    have h3 := congrArg (· ≫ T.hom) h1
    simpa only [Category.assoc, Over.w] using h3.symm)
  let l : W ⟶ pullback 𝒳.π R.hom := pullback.lift (p ≫ pullback.fst _ _) (𝟙 W) (by
    rw [Category.assoc, pullback.condition, Category.id_comp]
    exact (Category.assoc _ _ _).symm)
  have hl1 : l ≫ pullback.fst _ _ = p ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hl2 : l ≫ pullback.snd _ _ = 𝟙 W := pullback.lift_snd _ _ _
  refine ⟨R, r, r', l, h1, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, changeParam_fst, hl1]
    · rw [Category.assoc, changeParam_snd, reassoc_of% hl2]
      rfl
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, changeParam_fst, hl1, h2]
    · rw [Category.assoc, changeParam_snd, reassoc_of% hl2]
      rfl

variable (𝒳 g) in
/-- Families of degree `g` glue along open covers of the parameter scheme. -/
theorem glues : OverGluing.Glues (famFunctor 𝒳 g) := by
  intro T 𝒰 (x : ∀ i, Fam 𝒳 g (Over.mk (𝒰.f i ≫ T.hom))) hx
  let a (i : 𝒰.I₀) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T := Over.homMk (𝒰.f i) rfl
  have (i : 𝒰.I₀) : IsOpenImmersion (a i).left := inferInstanceAs (IsOpenImmersion (𝒰.f i))
  obtain ⟨J, hJ, huniq⟩ := existsUnique_ideal (fun i ↦ changeParam 𝒳 (a i)) (fun y ↦ by
      obtain ⟨i, t, ht⟩ := 𝒰.exists_eq (pullback.snd 𝒳.π T.hom y)
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_changeParam 𝒳 (a i))
        y t ht.symm
      exact ⟨i, z, hz⟩) (fun i ↦ (x i).1) fun i j y z hyz ↦ by
    let W := pullback (changeParam 𝒳 (a i)) (changeParam 𝒳 (a j))
    let p : W ⟶ _ := pullback.fst _ _
    let q : W ⟶ _ := pullback.snd _ _
    have hpq : p ≫ changeParam 𝒳 (a i) = q ≫ changeParam 𝒳 (a j) := pullback.condition
    obtain ⟨w, hwy, hwz⟩ := Scheme.Pullback.exists_preimage_pullback y z hyz
    refine ⟨W, p, q, w, inferInstance, inferInstance, hpq, hwy, hwz, ?_⟩
    obtain ⟨R, r, r', l, hr, hl, hl'⟩ := exists_common_param (a i) (a j) p q hpq
    have key : (x i).pull r = (x j).pull r' := hx i j R r r' hr
    have := congrArg (fun I : Fam 𝒳 g R ↦ I.1.comap l) key
    change ((x i).1.comap _).comap l = ((x j).1.comap _).comap l at this
    rwa [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hl, hl'] at this
  have hsq (i : 𝒰.I₀) : ∃ k, IsPullback (x i).1.subschemeι k (changeParam 𝒳 (a i))
      J.subschemeι := by
    rw [← hJ i]
    exact isPullback_comap _ _
  choose k hk using hsq
  have hsq' (i : 𝒰.I₀) := isPullback_total (a i) (hk i)
  have h1 : Flat (J.subschemeι ≫ pullback.snd 𝒳.π T.hom) :=
    of_cover (P := @Flat) _ 𝒰 _ k _ hsq' fun i ↦ (x i).2.flat
  have h2 : IsFinite (J.subschemeι ≫ pullback.snd 𝒳.π T.hom) :=
    of_cover (P := @IsFinite) _ 𝒰 _ k _ hsq' fun i ↦ (x i).2.finite
  have h3 : LocallyOfFinitePresentation (J.subschemeι ≫ pullback.snd 𝒳.π T.hom) :=
    of_cover (P := @LocallyOfFinitePresentation) _ 𝒰 _ k _ hsq' fun i ↦ (x i).2.lofp
  refine ⟨⟨J, inferInstance, h1, h2, h3, fun t ↦ ?_⟩, fun i ↦ Subtype.ext (hJ i),
    fun J' hJ' ↦ Subtype.ext (huniq J'.1 fun i ↦ congrArg Subtype.val (hJ' i))⟩
  obtain ⟨i, t, rfl⟩ := 𝒰.exists_eq t
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ (hsq' i) t).symm.trans ((x i).2.rank t)

end SectionConjecture.PointHilbert
