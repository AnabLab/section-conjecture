import SectionConjecture.Standard.RelativePic.UniversalInjectivity
import SectionConjecture.Standard.RelativePic.BaseChange

/-!
# Universal constancy of functions for a pointed proper flat family over a DVR

For a proper flat family with geometrically reduced and connected fibres, the augmented
Čech differential is injective on the generic and special fibres. Its cokernel is then flat
over the DVR, so it remains injective after every base change.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace SectionConjecture.RelPic

open UniversalFunctions

section Cover

variable {R : Type} [CommRing R] {X : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
/-- A finite disjoint union of affine opens covers a compact scheme. A map from a
local scheme lifts through this cover since one member contains its closed point. -/
theorem exists_affine_cover_lift [IsLocalRing R] [CompactSpace X]
    (s : Spec (.of R) ⟶ X) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Surjective p ∧ Flat p ∧ IsAffine Y ∧
      ∃ t : Spec (.of R) ⟶ Y, t ≫ p = s := by
  let U := X.affineCover.finiteSubcover
  let p : ∐ U.X ⟶ X := Sigma.desc U.f
  refine ⟨_, p, ⟨fun x ↦ ?_⟩, ?_, inferInstance, ?_⟩
  · obtain ⟨i, y, rfl⟩ := U.exists_eq x
    use Sigma.ι U.X i y
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) (sigmaOpenCover _)]
    exact fun i ↦ by simpa [p] using
      (IsZariskiLocalAtSource.of_isOpenImmersion (P := @Flat) (U.f i))
  · obtain ⟨i, y, hy⟩ := U.exists_eq (s (IsLocalRing.closedPoint R))
    have hr : Set.range s ⊆ Set.range (U.f i) := by
      rintro _ ⟨z, rfl⟩
      exact ((IsLocalRing.specializes_closedPoint z).map s.continuous).mem_open
        (U.f i).opensRange.isOpen ⟨y, hy⟩
    refine ⟨IsOpenImmersion.lift (U.f i) s hr ≫ Sigma.ι U.X i, ?_⟩
    rw [Category.assoc, Sigma.ι_comp_desc, IsOpenImmersion.lift_fac]

end Cover

/-- If the pullback of a morphism with section induces an isomorphism on global
functions for each affine base change, it does so for every base change. -/
theorem isIso_appTop_of_affine_baseChange {S X : Scheme.{0}} (f : X ⟶ S) (s : S ⟶ X)
    (hs : s ≫ f = 𝟙 S)
    (hi : ∀ (T : Scheme.{0}) [IsAffine T] (u : T ⟶ S), IsIso (pullback.snd f u).appTop)
    (T : Scheme.{0}) (u : T ⟶ S) : IsIso (pullback.snd f u).appTop := by
  let Y := pullback f u
  let p : Y ⟶ T := pullback.snd f u
  let t : T ⟶ Y := pullback.lift (u ≫ s) (𝟙 T) (by simp [Category.assoc, hs])
  have ht : t ≫ p = 𝟙 T := pullback.lift_snd _ _ _
  have hpt : p.appTop ≫ t.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, ht, Scheme.Hom.id_appTop]
  have htp : t.appTop ≫ p.appTop = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    refine Scheme.OpenCover.ext_elem _ _ (T.affineCover.pullback₁ p) ?_
    intro i
    let V := T.affineCover.X i
    let j : V ⟶ T := T.affineCover.f i
    let q : pullback p j ⟶ Y := pullback.fst p j
    let v : pullback p j ⟶ V := pullback.snd p j
    have e : IsPullback (q ≫ pullback.fst f u) v f (j ≫ u) :=
      (IsPullback.of_hasPullback p j).paste_horiz (IsPullback.of_hasPullback f u)
    have hv : IsIso v.appTop := by
      have : IsAffine V := Scheme.isAffine_affineCover T i
      have : IsIso (pullback.snd f (j ≫ u)).appTop := hi V (j ≫ u)
      have : IsIso e.isoPullback.hom.appTop :=
        inferInstanceAs (IsIso (Scheme.Γ.map e.isoPullback.hom.op))
      rw [← e.isoPullback_hom_snd, Scheme.Hom.comp_appTop]
      infer_instance
    let r : V ⟶ pullback p j :=
      pullback.lift (j ≫ t) (𝟙 V) (by simp [Category.assoc, ht])
    have hrq : r ≫ q = j ≫ t := pullback.lift_fst _ _ _
    have hrv : r ≫ v = 𝟙 V := pullback.lift_snd _ _ _
    have hvr : v.appTop ≫ r.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, hrv, Scheme.Hom.id_appTop]
    have hrv' : r.appTop ≫ v.appTop = 𝟙 _ := by
      apply (cancel_epi v.appTop).mp
      rw [← Category.assoc, hvr, Category.id_comp, Category.comp_id]
    have hq : p.appTop ≫ q.appTop = j.appTop ≫ v.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
      exact congrArg Scheme.Hom.appTop (pullback.condition (f := p) (g := j))
    have hj : t.appTop ≫ j.appTop = q.appTop ≫ r.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hrq]
    have he : (t.appTop ≫ p.appTop) ≫ q.appTop = q.appTop := by
      rw [Category.assoc, hq, ← Category.assoc, hj, Category.assoc, hrv', Category.comp_id]
    exact ConcreteCategory.congr_hom he a
  exact ⟨⟨t.appTop, hpt, htp⟩⟩

variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] (f : X ⟶ Spec (.of R)) [Flat f] [IsProper f]
  [GeometricallyReduced f] [GeometricallyConnected f] (s : Spec (.of R) ⟶ X)
  (hs : s ≫ f = 𝟙 _)

include hs

omit [IsDomain R] [IsDiscreteValuationRing R] [Flat f] in
private theorem field_fiber {K : Type} [Field K] (u : Spec (.of K) ⟶ Spec (.of R)) :
    IsIso (pullback.snd f u).appTop := by
  let t := pullback.lift (u ≫ s) (𝟙 _) (by simp [hs] : (u ≫ s) ≫ f = 𝟙 _ ≫ u)
  exact isIso_appTop_field _ t (pullback.lift_snd ..)

/-- Global functions commute with affine base change for this family.
Use the affine cover and its kernel pair, both flat over the DVR. -/
theorem affine_functions (T : Scheme.{0}) [IsAffine T] (u : T ⟶ Spec (.of R)) :
    IsIso (pullback.snd f u).appTop := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨Y, p, hp, hp', hY, t, ht⟩ := exists_affine_cover_lift s
  have ht' : t ≫ p ≫ f = 𝟙 _ := by rw [← Category.assoc, ht, hs]
  have : IsAffineHom p := IsAffineHom.of_comp p f
  let a := pullback.fst p p
  let b := pullback.snd p p
  have H : IsPullback a b p p := .of_hasPullback p p
  let := (scalars u).toAlgebra
  let := (scalars (p ≫ f)).toAlgebra
  let := (scalars (a ≫ p ≫ f)).toAlgebra
  have : Module.Flat R Γ(Y, ⊤) := flat_scalars (p ≫ f)
  have : Module.Flat R Γ(pullback p p, ⊤) := flat_scalars (a ≫ p ≫ f)
  apply (cech_iff f p t ht' H u (A := Γ(T, ⊤)) (Iso.refl _) (by rfl)).mp
  refine rTensor_injective_of_dvr (K := FractionRing R) _ ?_ ?_ _
  · let φ := CommRingCat.ofHom (algebraMap R (FractionRing R))
    exact (cech_iff f p t ht' H (Spec.map φ) (A := FractionRing R)
      (Scheme.ΓSpecIso _).symm (Scheme.ΓSpecIso_inv_naturality φ)).mpr
      (field_fiber f s hs _)
  · let φ := CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))
    exact (cech_iff f p t ht' H (Spec.map φ) (A := IsLocalRing.ResidueField R)
      (Scheme.ΓSpecIso _).symm (Scheme.ΓSpecIso_inv_naturality φ)).mpr
      (field_fiber f s hs _)

/-- The base supplies every global function, universally, for a pointed proper flat
family over a DVR with geometrically reduced and connected fibres. -/
theorem isIso_appTop_baseChange (T : Scheme.{0}) (u : T ⟶ Spec (.of R)) :
    IsIso (pullback.snd f u).appTop :=
  isIso_appTop_of_affine_baseChange f s hs (affine_functions f s hs) T u

end SectionConjecture.RelPic
