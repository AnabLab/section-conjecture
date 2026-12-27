import SectionConjecture.Standard.RelativePic.Cech

/-!
# The augmented Čech differential under affine base change

On the affine cover and its kernel pair, global sections after base change are tensor
products. Under these identifications the same three maps compute the differential.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.RelPic

namespace UniversalFunctions

section Coordinates

variable {R : Type} [CommRing R] {X Y W : Scheme.{0}}

variable {T V B : Scheme.{0}} {A : Type} [CommRing A] [Algebra R A]

/-- Pullback of constants from the affine base. -/
abbrev scalars (f : X ⟶ Spec (.of R)) : R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

/-- The coordinate ring of a flat affine scheme is flat over the base ring. -/
theorem flat_scalars [IsAffine X] (f : X ⟶ Spec (.of R)) [Flat f] :
    (scalars f).Flat := by
  refine RingHom.Flat.comp ?_ f.flat_appTop
  exact RingHom.Flat.of_bijective
    ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of R)).inv).mp inferInstance)

variable (f : X ⟶ Spec (.of R)) (g : W ⟶ Spec (.of R))

/-- The linear map on functions of a morphism over the base. -/
def restrict (a : W ⟶ X) (ha : a ≫ f = g) :
    letI := (scalars f).toAlgebra
    letI := (scalars g).toAlgebra
    Γ(X, ⊤) →ₗ[R] Γ(W, ⊤) := by
  letI := (scalars f).toAlgebra
  letI := (scalars g).toAlgebra
  exact AlgHom.toLinearMap (show Γ(X, ⊤) →ₐ[R] Γ(W, ⊤) from
    { a.appTop.hom with
      commutes' := fun r => by
        change a.appTop (scalars f r) = scalars g r
        rw [← ha, scalars, scalars, Scheme.Hom.comp_appTop]
        rfl })

variable {f g} {u : T ⟶ Spec (.of R)}
  (e : CommRingCat.of A ≅ Γ(T, ⊤))
  (he : CommRingCat.ofHom (algebraMap R A) ≫ e.hom =
    (Scheme.ΓSpecIso (.of R)).inv ≫ u.appTop)
  {l : V ⟶ X} {r : V ⟶ T} (H : IsPullback l r f u)

include he H

private theorem square [IsAffine X] [IsAffine T] :
    IsPushout (CommRingCat.ofHom (scalars f)) (CommRingCat.ofHom (algebraMap R A))
      l.appTop (e.hom ≫ r.appTop) := by
  refine (isPushout_appTop_of_isPullback H).of_iso (Scheme.ΓSpecIso (.of R))
    (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_ ?_
  · change f.appTop ≫ 𝟙 _ = _ ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop
    simp
  · rw [← cancel_mono e.hom]
    simp [he]
  · simp
  · simp

/-- Sections on a base change of an affine scheme, with the formula on pure tensors. -/
theorem coordinates [IsAffine X] [IsAffine T] :
    letI := (scalars f).toAlgebra
    ∃ E : Γ(X, ⊤) ⊗[R] A ≃+* Γ(V, ⊤),
      ∀ (x : Γ(X, ⊤)) (y : A), E (x ⊗ₜ[R] y) = l.appTop x * r.appTop (e.hom y) := by
  let := (scalars f).toAlgebra
  let P := CommRingCat.isPushout_tensorProduct R Γ(X, ⊤) A
  let Q := square e he H
  let E := P.isoIsPushout _ _ Q
  refine ⟨E.commRingCatIsoToRingEquiv, fun x y => ?_⟩
  have hx : E.hom (x ⊗ₜ[R] (1 : A)) = l.appTop x :=
    ConcreteCategory.congr_hom (P.inl_isoIsPushout_hom _ _ Q) x
  have hy : E.hom ((1 : Γ(X, ⊤)) ⊗ₜ[R] y) = r.appTop (e.hom y) :=
    ConcreteCategory.congr_hom (P.inr_isoIsPushout_hom _ _ Q) y
  change E.hom _ = _
  rw [← hx, ← hy, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

omit he H in
private theorem appTop_apply {Z : Scheme.{0}} (a : Z ⟶ W) (b : W ⟶ X) (x : Γ(X, ⊤)) :
    a.appTop (b.appTop x) = (a ≫ b).appTop x := by rw [Scheme.Hom.comp_appTop]; rfl

variable {l' : B ⟶ W} {r' : B ⟶ T} (H' : IsPullback l' r' g u)

include H' in
/-- Transfer the augmented Čech equation through the tensor description on both charts. -/
theorem tensor_iff [IsAffine X] [IsAffine W] [IsAffine T]
    {a b c : W ⟶ X} (ha : a ≫ f = g) (hb : b ≫ f = g) (hc : c ≫ f = g)
    {a' b' c' : B ⟶ V} (ha' : a' ≫ l = l' ≫ a) (hb' : b' ≫ l = l' ≫ b)
    (hc' : c' ≫ l = l' ≫ c) (har : a' ≫ r = r') (hbr : b' ≫ r = r') (hcr : c' ≫ r = r') :
    letI := (scalars f).toAlgebra
    letI := (scalars g).toAlgebra
    Function.Injective ((restrict f g a ha - restrict f g b hb + restrict f g c hc).rTensor A) ↔
      ∀ x : Γ(V, ⊤), a'.appTop x - b'.appTop x + c'.appTop x = 0 → x = 0 := by
  let := (scalars f).toAlgebra
  let := (scalars g).toAlgebra
  let d := restrict f g a ha - restrict f g b hb + restrict f g c hc
  obtain ⟨E, hE⟩ := coordinates e he H
  obtain ⟨F, hF⟩ := coordinates e he H'
  have eval (t : Γ(X, ⊤) ⊗[R] A) : F (d.rTensor A t) =
      a'.appTop (E t) - b'.appTop (E t) + c'.appTop (E t) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, hF, hE]
      change l'.appTop (a.appTop x - b.appTop x + c.appTop x) * _ = _
      simp only [map_mul, map_add, map_sub, appTop_apply a' l, appTop_apply b' l,
        appTop_apply c' l, ha', hb', hc', appTop_apply a' r, appTop_apply b' r,
        appTop_apply c' r, har, hbr, hcr, ← appTop_apply l', add_mul, sub_mul]
  change Function.Injective (d.rTensor A) ↔ _
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x
    obtain ⟨t, rfl⟩ := E.surjective x
    rw [← eval, map_eq_zero_iff F F.injective, map_eq_zero_iff E E.injective]
    exact h t
  · intro h t ht
    apply E.injective
    rw [map_zero]
    apply h
    rw [← eval, ht, map_zero]

end Coordinates

variable {S X Y W T : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- Pulling the kernel pair of the affine cover across a change of base. -/
private theorem cechSquare {U V B : Scheme.{0}}
    {p : Y ⟶ X} {p' : V ⟶ U} {l : V ⟶ Y} {k : U ⟶ X}
    (hp : IsPullback l p' p k) {a b : W ⟶ Y} (h : IsPullback a b p p)
    {a' b' : B ⟶ V} (h' : IsPullback a' b' p' p') :
    ∃ w : B ⟶ W, IsPullback w a' a l ∧ w ≫ b = b' ≫ l := by
  let w := h.lift (a' ≫ l) (b' ≫ l) (by simp only [Category.assoc, hp.w, h'.w_assoc])
  have hw : w ≫ b = b' ≫ l := h.lift_snd ..
  refine ⟨w, ?_, hw⟩
  apply IsPullback.of_right _ (show w ≫ a = a' ≫ l from h.lift_fst ..) h.flip
  rw [hw, hp.w]
  exact h'.flip.paste_horiz hp

variable (f : X ⟶ Spec (.of R)) (p : Y ⟶ X) (s : Spec (.of R) ⟶ Y)
  (hs : s ≫ p ≫ f = 𝟙 _) {a b : W ⟶ Y} (h : IsPullback a b p p)

include hs h

/-- Injectivity of the normalized Čech differential over a parameter algebra is
equivalent to constancy of functions on the corresponding family. -/
theorem cech_iff [Flat p] [Surjective p] [QuasiCompact p] [IsAffine Y] [IsAffine W]
    [IsAffine T] (u : T ⟶ Spec (.of R)) (e : CommRingCat.of A ≅ Γ(T, ⊤))
    (he : CommRingCat.ofHom (algebraMap R A) ≫ e.hom =
      (Scheme.ΓSpecIso (.of R)).inv ≫ u.appTop) :
    letI := (scalars (p ≫ f)).toAlgebra
    letI := (scalars (a ≫ p ≫ f)).toAlgebra
    Function.Injective ((restrict (p ≫ f) (a ≫ p ≫ f) a rfl -
      restrict (p ≫ f) (a ≫ p ≫ f) b (h.w_assoc f).symm +
      restrict (p ≫ f) (a ≫ p ≫ f) (a ≫ p ≫ f ≫ s)
        (by simp only [Category.assoc, hs, Category.comp_id])).rTensor A) ↔
      IsIso (pullback.snd f u).appTop := by
  let k := pullback.fst f u
  let f' := pullback.snd f u
  let l := pullback.fst p k
  let p' := pullback.snd p k
  let s' := pullback.lift (u ≫ s ≫ p) (𝟙 T) (by simp [hs] : (u ≫ s ≫ p) ≫ f = 𝟙 T ≫ u)
  have hsk : s' ≫ k = u ≫ s ≫ p := pullback.lift_fst ..
  let t := pullback.lift (u ≫ s) s' (by rw [hsk, Category.assoc] : (u ≫ s) ≫ p = s' ≫ k)
  have htl : t ≫ l = u ≫ s := pullback.lift_fst ..
  have htp : t ≫ p' = s' := pullback.lift_snd ..
  have ht : t ≫ p' ≫ f' = 𝟙 _ := by
    rw [← Category.assoc, htp]
    exact pullback.lift_snd ..
  let a' := pullback.fst p' p'
  let b' := pullback.snd p' p'
  have H : IsPullback l (p' ≫ f') (p ≫ f) u :=
    (IsPullback.of_hasPullback p k).paste_vert (IsPullback.of_hasPullback f u)
  have H' : IsPullback a' b' p' p' := .of_hasPullback _ _
  obtain ⟨w, hw, hwb⟩ := cechSquare (IsPullback.of_hasPullback p k) h H'
  have hwc : (a' ≫ p' ≫ f' ≫ t) ≫ l = w ≫ a ≫ p ≫ f ≫ s := by
    have Hs := H.w_assoc s
    simp only [Category.assoc] at Hs
    simp only [Category.assoc, htl, hw.w_assoc, Hs, l]
  have hwcr : (a' ≫ p' ≫ f' ≫ t) ≫ p' ≫ f' = a' ≫ p' ≫ f' := by
    simp only [Category.assoc, ht, Category.comp_id]
  have hwbr : b' ≫ p' ≫ f' = a' ≫ p' ≫ f' := (H'.w_assoc _).symm
  refine (tensor_iff e he H (hw.paste_vert H) (a := a) (b := b) (c := a ≫ p ≫ f ≫ s)
    rfl (h.w_assoc f).symm (by simp [hs]) hw.w.symm hwb.symm hwc rfl hwbr hwcr).trans ?_
  exact ⟨isIso_of_cech_zero f' p' t ht H', cech_zero_of_isIso f' p' t ht H'⟩

end UniversalFunctions

end SectionConjecture.RelPic
