import SectionConjecture.Standard.CoverSpecialization.DiscreteUnion
import SectionConjecture.Standard.CoverSpecialization.Normalization

/-!
# The generic points of the special fibre

For a smooth scheme over a valuation ring `W` which is a union of discrete valuation rings, defined
over all of them, we find finitely many points of the special fibre which generize all its points and
where all functions are constants times units.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SectionConjecture.Standard.CoverSpecialization

theorem fromSpec_comp_eq {W : Type} [CommRing W] {X : Scheme.{0}} (p : X ⟶ Spec (.of W))
    {O : X.Opens} (hO : IsAffineOpen O) : hO.fromSpec ≫ p = Spec.map (constants p O) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hO le_top, constants,
    Spec.map_comp]
  congr 1
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]

theorem minimalPrimes_finite_of_isNoetherianRing_quotient {C : Type*} [CommRing C] (J : Ideal C)
    [IsNoetherianRing (C ⧸ J)] : J.minimalPrimes.Finite := by
  rw [Ideal.minimalPrimes_eq_comap]
  exact (minimalPrimes.finite_of_isNoetherianRing _).image _

theorem isNoetherianRing_quotient_map {W C : Type} [CommRing W] [IsLocalRing W] [CommRing C]
    (φ : W →+* C) (hφ : φ.Smooth) :
    IsNoetherianRing (C ⧸ (IsLocalRing.maximalIdeal W).map φ) := by
  algebraize [φ]
  let 𝔪 := IsLocalRing.maximalIdeal W
  let _ : Field (W ⧸ 𝔪) := Ideal.Quotient.field _
  let _ : Algebra (W ⧸ 𝔪) (C ⧸ 𝔪.map φ) := Ideal.Quotient.algebraQuotientMapQuotient
  have : IsScalarTower W (W ⧸ 𝔪) (C ⧸ 𝔪.map φ) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType W (C ⧸ 𝔪.map φ) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ W (𝔪.map φ)) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType (W ⧸ 𝔪) (C ⧸ 𝔪.map φ) :=
    .of_restrictScalars_finiteType W _ _
  exact Algebra.FiniteType.isNoetherianRing (W ⧸ 𝔪) _

variable {W I : Type} [CommRing W] [IsDomain W] [IsLocalRing W] [Preorder I] [IsDirectedOrder I]
  {R : I → Subring W} (hR : IsDiscreteUnion R) {D : Type} [CommRing D] (γ : D →+* W)
  (hγ : ∀ i d, γ d ∈ R i) {X₀ : Scheme.{0}} (f : X₀ ⟶ Spec (.of D)) [Smooth f] [QuasiCompact f]

include hR hγ

theorem exists_finite_genericPoints : ∃ T : Set ↥(pullback f (Spec.map (CommRingCat.ofHom γ))),
    T.Finite ∧
    (∀ ξ ∈ T, ∃ O : (pullback f (Spec.map (CommRingCat.ofHom γ))).Opens, IsAffineOpen O ∧ ξ ∈ O ∧
      ∀ c : Γ(_, O), (∀ s, ξ ∈ Scheme.basicOpen _ s → s * c ≠ 0) →
        ∃ s, ξ ∈ Scheme.basicOpen _ s ∧ ∃ t, ξ ∈ Scheme.basicOpen _ t ∧ ∃ w : W,
          s * c = t * constants (pullback.snd f (Spec.map (CommRingCat.ofHom γ))) O w) ∧
    ∀ y, pullback.snd f (Spec.map (CommRingCat.ofHom γ)) y = IsLocalRing.closedPoint W →
      ∃ ξ ∈ T, ξ ⤳ y ∧
        pullback.snd f (Spec.map (CommRingCat.ofHom γ)) ξ = IsLocalRing.closedPoint W := by
  let X := pullback f (Spec.map (CommRingCat.ofHom γ))
  let g : X ⟶ X₀ := pullback.fst _ _
  let p : X ⟶ Spec (.of W) := pullback.snd _ _
  have hsq : IsPullback g p f (Spec.map (CommRingCat.ofHom γ)) := IsPullback.of_hasPullback _ _
  have : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom) hsq.flip inferInstance
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X₀.affineCover.finiteSubcover
  have hO₀ (i : 𝒰.I₀) : IsAffineOpen (𝒰.f i).opensRange := isAffineOpen_opensRange _
  have hO (i : 𝒰.I₀) : IsAffineOpen (g ⁻¹ᵁ (𝒰.f i).opensRange) := (hO₀ i).preimage g
  let J (i : 𝒰.I₀) : Ideal Γ(X, g ⁻¹ᵁ (𝒰.f i).opensRange) :=
    (IsLocalRing.maximalIdeal W).map (constants p (g ⁻¹ᵁ (𝒰.f i).opensRange)).hom
  have hp (i : 𝒰.I₀) (x : PrimeSpectrum Γ(X, g ⁻¹ᵁ (𝒰.f i).opensRange)) :
      p ((hO i).fromSpec x) = IsLocalRing.closedPoint W ↔ J i ≤ x.asIdeal := by
    have h : p ((hO i).fromSpec x) = Spec.map (constants p _) x :=
      congrArg (fun q : Spec _ ⟶ Spec (.of W) ↦ q x) (fromSpec_comp_eq p (hO i))
    rw [h, Ideal.map_le_iff_le_comap]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (congrArg PrimeSpectrum.asIdeal h).ge
    · exact PrimeSpectrum.ext ((IsLocalRing.maximalIdeal.isMaximal W).eq_of_le
        (Ideal.IsPrime.ne_top (Ideal.IsPrime.comap _)) h).symm
  let T : Set X := ⋃ i, (hO i).fromSpec '' {x | x.asIdeal ∈ (J i).minimalPrimes}
  refine ⟨T, ?_, fun ξ hξ ↦ ?_, fun y hy ↦ ?_⟩
  · have : Finite 𝒰.I₀ := inferInstance
    refine Set.finite_iUnion fun i ↦ Set.Finite.image _ ?_
    refine Set.Finite.preimage (fun x _ y _ h ↦ PrimeSpectrum.ext h) ?_
    have : IsNoetherianRing (_ ⧸ J i) := isNoetherianRing_quotient_map _ (smooth_constants p (hO i))
    exact minimalPrimes_finite_of_isNoetherianRing_quotient (J i)
  · obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hξ
    refine ⟨_, hO i, ?_, fun c hc ↦ ?_⟩
    · rw [← SetLike.mem_coe, ← (hO i).range_fromSpec]
      exact ⟨x, rfl⟩
    let O₀ := (𝒰.f i).opensRange
    have hbO (s : Γ(X, g ⁻¹ᵁ O₀)) : s ∉ x.asIdeal ↔ (hO i).fromSpec x ∈ X.basicOpen s := by
      have h := (hO i).fromSpec_preimage_basicOpen s
      have h' : x ∈ (hO i).fromSpec ⁻¹ᵁ X.basicOpen s ↔ (hO i).fromSpec x ∈ X.basicOpen s := Iff.rfl
      rw [← h', h]
      rfl
    have hpo := isPushout_constants γ hsq (hO₀ i)
    let _ : Algebra D W := γ.toAlgebra
    let _ : Algebra D Γ(X₀, O₀) := (constants f O₀).hom.toAlgebra
    let _ : Algebra Γ(X₀, O₀) Γ(X, g ⁻¹ᵁ O₀) := (g.app O₀).hom.toAlgebra
    let _ : Algebra W Γ(X, g ⁻¹ᵁ O₀) := (constants p (g ⁻¹ᵁ O₀)).hom.toAlgebra
    let _ : Algebra D Γ(X, g ⁻¹ᵁ O₀) := ((constants p (g ⁻¹ᵁ O₀)).hom.comp γ).toAlgebra
    have : IsScalarTower D W Γ(X, g ⁻¹ᵁ O₀) := .of_algebraMap_eq' rfl
    have : IsScalarTower D Γ(X₀, O₀) Γ(X, g ⁻¹ᵁ O₀) :=
      .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hpo.w).symm
    have : Algebra.Smooth D Γ(X₀, O₀) := smooth_constants f (hO₀ i)
    have : Algebra.IsPushout D W Γ(X₀, O₀) Γ(X, g ⁻¹ᵁ O₀) :=
      CommRingCat.isPushout_iff_isPushout.mp hpo.flip
    obtain ⟨s, hs, t, ht, w, hw⟩ := hR.exists_mul_eq (D := D) (C₀ := Γ(X₀, O₀)) hγ x.asIdeal hx c
      fun s hs ↦ hc s ((hbO s).mp hs)
    exact ⟨s, (hbO s).mp hs, t, (hbO t).mp ht, w, hw⟩
  · obtain ⟨i, z, hz⟩ := 𝒰.exists_eq (g y)
    have hyO : y ∈ g ⁻¹ᵁ (𝒰.f i).opensRange := ⟨z, hz⟩
    let q := (hO i).primeIdealOf ⟨y, hyO⟩
    have hq : (hO i).fromSpec q = y := (hO i).fromSpec_primeIdealOf ⟨y, hyO⟩
    obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_minimalPrimes_le ((hp i q).mp (hq ▸ hy))
    let x : PrimeSpectrum Γ(X, g ⁻¹ᵁ (𝒰.f i).opensRange) := ⟨𝔭, h𝔭.1.1⟩
    refine ⟨(hO i).fromSpec x, Set.mem_iUnion.mpr ⟨i, x, h𝔭, rfl⟩, ?_, (hp i x).mpr h𝔭.1.2⟩
    have : x ⤳ q := (PrimeSpectrum.le_iff_specializes x q).mp hle
    rw [← hq]
    exact this.map (hO i).fromSpec.continuous

end SectionConjecture.Standard.CoverSpecialization
