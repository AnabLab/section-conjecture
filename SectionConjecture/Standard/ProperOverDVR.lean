import SectionConjecture.Standard.ProperOverHenselian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Properness over a discrete valuation ring from the special fibre

`SpecialFibre.isProper_of_isProper_specialFibre` reduces to the completion, where
`SpecialFibre.isProper_of_section` applies: properness descends along the faithfully flat map to
the completion, and along extensions of the residue field.
-/

noncomputable section

namespace SectionConjecture.Standard.SpecialFibre

open AlgebraicGeometry CategoryTheory Limits

universe u

/-- Properness of a separated morphism of finite type descends along flat surjective
quasi-compact morphisms (Stacks, Tag 02L1). -/
theorem isProper_of_isProper_snd {X S T : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] (t : T ⟶ S) [Surjective t] [Flat t] [QuasiCompact t]
    (h : IsProper (pullback.snd f t)) : IsProper f := by
  have : UniversallyClosed f := MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (IsPullback.of_hasPullback f t).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance
  exact { }

/-- Base change in two steps. -/
theorem isProper_snd_comp_iff {X S T U : Scheme.{u}} (f : X ⟶ S) (t : T ⟶ S) (v : U ⟶ T) :
    IsProper (pullback.snd f (v ≫ t)) ↔ IsProper (pullback.snd (pullback.snd f t) v) := by
  rw [← pullbackLeftPullbackSndIso_hom_snd f t v]
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).symm

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Let `X` be a separated scheme of finite type over a discrete valuation ring `R`, with a
section and geometrically connected fibres. If the base change of the special fibre to some field
is proper, then `X` is proper over `R`. -/
theorem isProper_of_isProper_specialFibre {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (s : Spec (.of R) ⟶ X) (hsf : s ≫ f = 𝟙 _)
    [GeometricallyConnected f] {κ : Type} [Field κ] (φ : R →+* κ)
    (hφ : RingHom.ker φ = IsLocalRing.maximalIdeal R)
    (h : IsProper (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))) : IsProper f := by
  let v := IsDiscreteValuationRing.maximalIdeal R
  let S := v.adicCompletionIntegers (FractionRing R)
  have hloc : IsLocalHom (algebraMap R S) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap R S)).out 1 5).mpr
      (v.under_maximalIdeal_adicCompletionIntegers (K := FractionRing R))
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let a : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have : Flat a := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Surjective a := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  refine isProper_of_isProper_snd f a ?_
  -- the special fibre over the residue field of `R`
  have hψ : ∀ x ∈ IsLocalRing.maximalIdeal R, φ x = 0 := fun x hx => by rwa [← hφ] at hx
  let ψ : IsLocalRing.ResidueField R →+* κ := Ideal.Quotient.lift _ φ hψ
  have h1 : IsProper (pullback.snd f
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by
    have h2 : Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    rw [h2, isProper_snd_comp_iff] at h
    let := ψ.toAlgebra
    have : Flat (Spec.map (CommRingCat.ofHom ψ)) :=
      Flat.SpecMap_iff.mpr (inferInstanceAs (Module.Flat (IsLocalRing.ResidueField R) κ))
    have : Surjective (Spec.map (CommRingCat.ofHom ψ)) :=
      ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat
        (A := IsLocalRing.ResidueField R) (B := κ)⟩
    exact isProper_of_isProper_snd _ _ h
  refine isProper_of_section (pullback.snd f a) (pullback.lift (a ≫ s) (𝟙 _) (by simp [hsf]))
    (pullback.lift_snd _ _ _) ?_ ?_
  · let b := Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S)))
    have : ConnectedSpace (pullback (pullback.snd f a) b : Scheme.{0}) :=
      GeometricallyConnected.geometrically_connectedSpace (f := pullback.snd f a) b _ _
        (IsPullback.of_hasPullback _ b)
    have hr : Set.range (pullback.fst (pullback.snd f a) b) =
        (pullback.snd f a) ⁻¹' {(⊥ : PrimeSpectrum S)} := by
      rw [Scheme.Pullback.range_fst]
      congr 1
      change Set.range (PrimeSpectrum.comap (algebraMap S (FractionRing S))) = _
      refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨Set.range_nonempty _, ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x ⊥]
      refine PrimeSpectrum.ext ?_
      change Ideal.comap _ (⊥ : Ideal _) = ⊥
      exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective S (FractionRing S))
    rw [← hr]
    exact isPreconnected_range (pullback.fst (pullback.snd f a) b).continuous
  · rw [← isProper_snd_comp_iff]
    have h2 : Spec.map (CommRingCat.ofHom (IsLocalRing.residue S)) ≫ a =
        Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map (algebraMap R S))) ≫
          Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
    rw [h2, isProper_snd_comp_iff]
    infer_instance

end SectionConjecture.Standard.SpecialFibre
