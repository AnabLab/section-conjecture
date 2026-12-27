import SectionConjecture.Standard.ModelMorphism
import SectionConjecture.PartI.TensorCentre
import SectionConjecture.Foundations.AbelJacobiBaseChange
import OAI.NumberTheory.ShaAV.Statement.Spec

/-!
# Automorphisms of smooth proper models and their function fields
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private theorem model_hom_ext (C : SmoothProjCurve k) (η : SAV.spec k E ⟶ C.toOver)
    (hη : Flat η.left) {f g : C.toOver ⟶ C.toOver} (h : η ≫ f = η ≫ g) : f = g := by
  have : IsIntegral C.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton C.toOver.hom
  have : Flat η.left := hη
  have : Nonempty (SAV.spec k E).left := inferInstanceAs (Nonempty (Spec (.of E)))
  have : IsDominant η.left := η.left.isDominant_of_flat
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated C.toOver.hom
    (f.w.trans g.w.symm) η.left (congrArg Over.Hom.left h))

/-- An automorphism of a smooth projective model gives an algebra automorphism of the
presented function field, with the contravariant compatibility on spectra. This is the
generic-point step in descent of the curve automorphism in the split of S1 (N5b, #1977). -/
theorem exists_field_aut_of_model_iso (C : SmoothProjCurve k)
    (η : SAV.spec k E ⟶ C.toOver) (hη : Flat η.left ∧ Mono η.left)
    (a : C.toOver ≅ C.toOver) :
    ∃ σ : E ≃ₐ[k] E, η ≫ a.hom = SAV.specMap σ.toAlgHom ≫ η := by
  have : IsIntegral C.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton C.toOver.hom
  have : Flat η.left := hη.1
  have : Mono η.left := hη.2
  have : IsIso a.hom.left := inferInstanceAs (IsIso ((Over.forget _).map a.hom))
  obtain ⟨i, hi⟩ := Scheme.Hom.iso_of_flats (η.left ≫ a.hom.left) η.left
  let m : SAV.spec k E ⟶ SAV.spec k E := Over.homMk i.hom (by
    rw [← η.w, ← Category.assoc, hi, Category.assoc, Over.w a.hom])
  obtain ⟨f, hf⟩ := SAV.specMap_surjective m
  have hi' : IsIso (SAV.specMap f).left := by
    rw [hf]
    exact inferInstanceAs (IsIso i.hom)
  have hbij : Function.Bijective f :=
    isIso_SpecMap_iff.mp
      (show IsIso (Spec.map (CommRingCat.ofHom f.toRingHom)) from hi')
  refine ⟨AlgEquiv.ofBijective f hbij, Over.OverMorphism.ext ?_⟩
  change η.left ≫ a.hom.left = (SAV.specMap f).left ≫ η.left
  rw [hf]
  exact hi.symm

/-- An algebra automorphism of the presented function field extends to a model
automorphism. Extend its inverse too, and check both composites at the generic point.
This is the extension step for S1 automorphism descent (N5b, #1977). -/
theorem exists_model_iso_of_field_aut (C : SmoothProjCurve k)
    (η : SAV.spec k E ⟶ C.toOver) (hη : Flat η.left ∧ Mono η.left) (σ : E ≃ₐ[k] E) :
    ∃ a : C.toOver ≅ C.toOver, η ≫ a.hom = SAV.specMap σ.toAlgHom ≫ η := by
  obtain ⟨m, hm, -⟩ := exists_unique_model_hom C C η hη η hη σ.toAlgHom
  obtain ⟨n, hn, -⟩ := exists_unique_model_hom C C η hη η hη σ.symm.toAlgHom
  refine ⟨⟨m, n, ?_, ?_⟩, hm⟩
  · apply model_hom_ext C η hη.1
    have e : σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id k E :=
      AlgHom.ext σ.apply_symm_apply
    rw [← Category.assoc, hm, Category.assoc, hn, ← Category.assoc, ← SAV.specMap_comp,
      e, SAV.specMap_id, Category.id_comp, Category.comp_id]
  · apply model_hom_ext C η hη.1
    have e : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id k E :=
      AlgHom.ext σ.symm_apply_apply
    rw [← Category.assoc, hn, Category.assoc, hm, ← Category.assoc, ← SAV.specMap_comp,
      e, SAV.specMap_id, Category.id_comp, Category.comp_id]

end SectionConjecture.Standard

namespace SectionConjecture.ConstantExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open scoped TensorProduct

variable {K F B Ω N M : Type} [Field K] [Field F] [Algebra K F]
  [Field B] [Algebra K B] [Field Ω] [Algebra K Ω]
  [Field N] [Algebra B N] [Algebra (B ⊗[K] F) N] [IsScalarTower B (B ⊗[K] F) N]
  [Field M] [Algebra Ω M] [Algebra (Ω ⊗[K] F) M] [IsScalarTower Ω (Ω ⊗[K] F) M]

/-- Projection between the base-changed models agrees with the map on their generic spectra
when the field inclusion respects the two tensor factors. This identifies the projection used
in the descent of the curve automorphism (N5b of S1, #1977). -/
theorem tensorGenericPoint_left_baseChangeProj (X : SmoothProjCurve K)
    (η : spec K F ⟶ X.toOver) (j : B →ₐ[K] Ω) (i : N →+* M)
    (hF : i.comp (inc (K := K) (E := F) B N) = inc (K := K) (E := F) Ω M)
    (hB : i.comp (algebraMap B N) = (algebraMap Ω M).comp j.toRingHom) :
    (tensorGenericPoint (k := Ω) (L := M) η).left ≫ SmoothProjCurve.baseChangeProj X.toOver j =
      Spec.map (CommRingCat.ofHom i) ≫ (tensorGenericPoint (k := B) (L := N) η).left := by
  apply bc_ext (L := B) (W := X.toOver)
  · rw [Category.assoc, baseChangeProj_bcFst, Category.assoc]
    change (tensorGenericPoint (k := Ω) (L := M) η).left ≫
        pullback.fst X.toOver.hom (spec K Ω).hom =
      Spec.map (CommRingCat.ofHom i) ≫ (tensorGenericPoint (k := B) (L := N) η).left ≫
        pullback.fst X.toOver.hom (spec K B).hom
    rw [tensorGenericPoint_left_fst (k := Ω) (L := M) η,
      tensorGenericPoint_left_fst (k := B) (L := N) η, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, hF]
  · simp only [Category.assoc, baseChangeProj_hom, Over.w_assoc, Over.w]
    change Spec.map (CommRingCat.ofHom (algebraMap Ω M)) ≫
      Spec.map (CommRingCat.ofHom j.toRingHom) =
      Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom (algebraMap B N))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hB]

/-- Compatible automorphisms of the fraction fields induce compatible model automorphisms,
since the base-change projection agrees with the inclusion on generic spectra. This gives
the projection equation for automorphism descent (N5b of S1, #1977). -/
theorem model_aut_baseChangeProj_of_field_compat [IsFractionRing (Ω ⊗[K] F) M]
    (X : SmoothProjCurve K) (η : spec K F ⟶ X.toOver) (hη : Flat η.left)
    (j : B →ₐ[K] Ω) (i : N →+* M)
    (hF : i.comp (inc (K := K) (E := F) B N) = inc (K := K) (E := F) Ω M)
    (hB : i.comp (algebraMap B N) = (algebraMap Ω M).comp j.toRingHom)
    (τM : Aut (X.baseChange Ω)) (τN : Aut (X.baseChange B))
    (σM : M ≃ₐ[Ω] M) (σN : N ≃ₐ[B] N)
    (hM : tensorGenericPoint (k := Ω) (L := M) η ≫ τM.hom =
      specMap σM.toAlgHom ≫ tensorGenericPoint (k := Ω) (L := M) η)
    (hN : tensorGenericPoint (k := B) (L := N) η ≫ τN.hom =
      specMap σN.toAlgHom ≫ tensorGenericPoint (k := B) (L := N) η)
    (hσ : σM.toRingHom.comp i = i.comp σN.toRingHom) :
    τM.hom.left ≫ SmoothProjCurve.baseChangeProj X.toOver j =
      SmoothProjCurve.baseChangeProj X.toOver j ≫ τN.hom.left := by
  let ηM := tensorGenericPoint (k := Ω) (L := M) η
  let ηN := tensorGenericPoint (k := B) (L := N) η
  let p := SmoothProjCurve.baseChangeProj X.toOver j
  have : GeometricallyIntegral (X.baseChange Ω).hom := (X.baseChangeModel Ω).geometricallyIntegral
  have : IsIntegral (X.baseChange Ω).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X.baseChange Ω).hom
  have : IsProper (X.baseChange B).hom := (X.baseChangeModel B).proper
  have : Flat ηM.left := tensorGenericPoint_flat η hη
  have : Nonempty (spec Ω M).left := inferInstanceAs (Nonempty (Spec (.of M)))
  have : IsDominant ηM.left := ηM.left.isDominant_of_flat
  have hp : ηM.left ≫ p = Spec.map (CommRingCat.ofHom i) ≫ ηN.left :=
    tensorGenericPoint_left_baseChangeProj X η j i hF hB
  have hm : ηM.left ≫ τM.hom.left = Spec.map (CommRingCat.ofHom σM.toRingHom) ≫ ηM.left :=
    congrArg Over.Hom.left hM
  have hn : ηN.left ≫ τN.hom.left = Spec.map (CommRingCat.ofHom σN.toRingHom) ≫ ηN.left :=
    congrArg Over.Hom.left hN
  change τM.hom.left ≫ p = p ≫ τN.hom.left
  refine ext_of_isDominant_of_isSeparated (X.baseChange B).hom ?_ ηM.left ?_
  · simp only [p, Category.assoc, baseChangeProj_hom, Over.w_assoc, Over.w]
  · calc
      ηM.left ≫ τM.hom.left ≫ p =
          Spec.map (CommRingCat.ofHom σM.toRingHom) ≫ ηM.left ≫ p := by
        rw [← Category.assoc, hm, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom σM.toRingHom) ≫ Spec.map (CommRingCat.ofHom i) ≫ ηN.left :=
        congrArg (fun q => Spec.map (CommRingCat.ofHom σM.toRingHom) ≫ q) hp
      _ = Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom σN.toRingHom) ≫ ηN.left := by
        rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hσ]
      _ = ηM.left ≫ p ≫ τN.hom.left := by rw [← hn, ← Category.assoc, ← hp, Category.assoc]

end SectionConjecture.ConstantExtension
