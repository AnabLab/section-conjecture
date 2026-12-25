import SectionConjecture.PartI.JetGluing
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import SectionConjecture.Curves.ModelPlaces

/-! # Lifting points through a finite cover and a first-order thickening -/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Limits

variable {k : Type} [Field k] {X Y : Over (Spec (.of k))}

private theorem exists_affine_finite_pullback {R : Type} [CommRing R] [Algebra k R]
    (f : Y ⟶ X) [IsFinite f.left] (x : SAV.spec k R ⟶ X) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (u : R →ₐ[k] B)
      (e : Spec (.of B) ≅ pullback f.left x.left) (c : SAV.spec k B ⟶ Y),
      u.toRingHom.Finite ∧ e.hom ≫ pullback.snd f.left x.left = (SAV.specMap u).left ∧
        c.left = e.hom ≫ pullback.fst f.left x.left ∧ c ≫ f = SAV.specMap u ≫ x := by
  let P := pullback f.left x.left
  have : IsAffine (SAV.spec k R).left := inferInstanceAs (IsAffine (Spec (.of R)))
  have : IsAffine P := isAffine_of_isAffineHom (pullback.snd f.left x.left)
  let e : Spec Γ(P, ⊤) ≅ P := P.isoSpec.symm
  let a := e.hom ≫ pullback.snd f.left x.left
  let : Algebra k Γ(P, ⊤) := AffinePoints.chartAlgebra (a ≫ (SAV.spec k R).hom)
  let a' : SAV.spec k Γ(P, ⊤) ⟶ SAV.spec k R := AffinePoints.chartPoint a
  obtain ⟨u, hu⟩ := SAV.specMap_surjective a'
  have he : e.hom ≫ pullback.snd f.left x.left = (SAV.specMap u).left :=
    (congrArg Over.Hom.left hu).symm
  have hfinite : u.toRingHom.Finite := by
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom u.toRingHom)).mp
    change IsFinite (SAV.specMap u).left
    rw [← he]
    change IsFinite (P.isoSpec.inv ≫ pullback.snd f.left x.left)
    infer_instance
  have hc : (e.hom ≫ pullback.fst f.left x.left) ≫ f.left = (SAV.specMap u ≫ x).left := by
    rw [Over.comp_left, Category.assoc, pullback.condition, ← Category.assoc, he]
  let c : SAV.spec k Γ(P, ⊤) ⟶ Y := Over.homMk (e.hom ≫ pullback.fst f.left x.left) (by
    rw [← Over.w f, ← Category.assoc, hc, Over.w])
  exact ⟨Γ(P, ⊤), inferInstance, inferInstance, u, e, c, hfinite, he, rfl,
    Over.OverMorphism.ext hc⟩

/-- A field-valued point lifts through a finite surjective morphism after a finite
extension of its field of definition. -/
theorem exists_lift_of_finite_surjective {K : Type} [Field K] [Algebra k K]
    (f : Y ⟶ X) [IsFinite f.left] [Surjective f.left] (η : SAV.spec k K ⟶ X) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (i : K →ₐ[k] L) (b : SAV.spec k L ⟶ Y),
      i.toRingHom.Finite ∧ b ≫ f = SAV.specMap i ≫ η := by
  obtain ⟨B, _, _, u, e, c, hu, _, _, hc⟩ := exists_affine_finite_pullback f η
  obtain ⟨y, _⟩ := (pullback.snd f.left η.left).surjective (IsLocalRing.closedPoint K)
  let : Nontrivial B := PrimeSpectrum.nontrivial (e.inv y)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let : m.IsMaximal := hm
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  let q : B →ₐ[k] B ⧸ m := Ideal.Quotient.mkₐ k m
  have hq : q.toRingHom.Finite := .of_surjective _ (Ideal.Quotient.mkₐ_surjective k m)
  refine ⟨B ⧸ m, inferInstance, inferInstance, q.comp u, SAV.specMap q ≫ c, hq.comp hu, ?_⟩
  rw [Category.assoc, hc, SAV.specMap_comp, Category.assoc]

/-- A field-valued point of a finite morphism extends over a finite algebra over any ring
on which its image is defined. -/
theorem exists_integral_model_of_lift {R L : Type} [CommRing R] [Algebra k R] [Field L]
    [Algebra k L] (f : Y ⟶ X) [IsFinite f.left] (x : SAV.spec k R ⟶ X) (j : R →ₐ[k] L)
    (b : SAV.spec k L ⟶ Y) (hb : b ≫ f = SAV.specMap j ≫ x) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (u : R →ₐ[k] B) (v : B →ₐ[k] L)
      (c : SAV.spec k B ⟶ Y),
      u.toRingHom.Finite ∧ v.comp u = j ∧ c ≫ f = SAV.specMap u ≫ x ∧ SAV.specMap v ≫ c = b := by
  obtain ⟨B, _, _, u, e, c, hu, he, hc, hcf⟩ := exists_affine_finite_pullback f x
  let ℓ := pullback.lift b.left (SAV.specMap j).left (congrArg Over.Hom.left hb)
  have hfst : ℓ ≫ pullback.fst f.left x.left = b.left := pullback.lift_fst ..
  have hsnd : ℓ ≫ pullback.snd f.left x.left = (SAV.specMap j).left := pullback.lift_snd ..
  have hproj : (ℓ ≫ e.inv) ≫ (SAV.specMap u).left = (SAV.specMap j).left := by
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, hsnd]
  let s : SAV.spec k L ⟶ SAV.spec k B := Over.homMk (ℓ ≫ e.inv) (by
    rw [← Over.w (SAV.specMap u), ← Category.assoc, hproj, Over.w])
  obtain ⟨v, hvs⟩ := SAV.specMap_surjective s
  have hv : (SAV.specMap v).left = ℓ ≫ e.inv := congrArg Over.Hom.left hvs
  refine ⟨B, inferInstance, inferInstance, u, v, c, hu, ?_, hcf, ?_⟩
  · apply SAV.specMap_injective
    apply Over.OverMorphism.ext
    rw [SAV.specMap_comp, Over.comp_left, hv, hproj]
  · apply Over.OverMorphism.ext
    rw [Over.comp_left, hv, hc, Category.assoc, Iso.inv_hom_id_assoc, hfst]

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory IsLocalRing

/-- A lifting of a point given by a local ring of X induces a splitting of the
coefficient homomorphism, by the universal property of the stalk. -/
theorem exists_split_of_stalk {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (π : S →+* R) [IsLocalHom π] {X : Scheme.{0}}
    (x : X) (e : X.presheaf.stalk x ≃+* R) (u : Spec (.of R) ⟶ X)
    (hu : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk x = u)
    (v : Spec (.of S) ⟶ X) (hv : Spec.map (CommRingCat.ofHom π) ≫ v = u) :
    ∃ s : R →+* S, (∀ a, π (s a) = a) ∧
      Spec.map (CommRingCat.ofHom s) ≫ u = v := by
  have he : IsLocalHom e.toRingHom := ⟨fun a ha ↦ (isLocalHom_equiv e).map_nonunit a ha⟩
  have h₁ : Spec.map (CommRingCat.ofHom π) (closedPoint R) = closedPoint S :=
    (isLocalHom_iff_comap_closedPoint π).mp inferInstance
  have h₂ : Spec.map (CommRingCat.ofHom e.toRingHom) (closedPoint R) =
      closedPoint (X.presheaf.stalk x) :=
    (isLocalHom_iff_comap_closedPoint e.toRingHom).mp he
  have h : v (closedPoint S) = x := by
    have hc := congrArg (fun z : Spec (.of R) ⟶ X ↦ z (closedPoint R)) (hv.trans hu.symm)
    change v (Spec.map (CommRingCat.ofHom π) (closedPoint R)) =
      X.fromSpecStalk x (Spec.map (CommRingCat.ofHom e.toRingHom) (closedPoint R)) at hc
    rwa [h₁, h₂, Scheme.fromSpecStalk_closedPoint] at hc
  have hfac : ∃ t : X.presheaf.stalk (v (closedPoint S)) ⟶ CommRingCat.of S,
      Spec.map t ≫ X.fromSpecStalk (v (closedPoint S)) = v :=
    ⟨Scheme.stalkClosedPointTo v, Scheme.Spec_stalkClosedPointTo_fromSpecStalk v⟩
  rw [h] at hfac
  obtain ⟨t, ht⟩ := hfac
  have hπ : t ≫ CommRingCat.ofHom π = CommRingCat.ofHom e.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, ht, hv, hu]
  let s := t.hom.comp e.symm.toRingHom
  refine ⟨s, fun a ↦ ?_, ?_⟩
  · exact (congrArg (fun f ↦ CommRingCat.Hom.hom f (e.symm a)) hπ).trans (e.apply_symm_apply a)
  · have hs : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom s = t := by
      ext a
      change t.hom (e.symm (e a)) = _
      rw [e.symm_apply_apply]
    rw [← hu, ← Category.assoc, ← Spec.map_comp, hs, ht]

end SectionConjecture.LocalCover
