import SectionConjecture.Foundations.CurveNormalModel
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Reducedness of the special fibre of a normal model

Commutative algebra and bookkeeping for `NormalModel.isReduced_specialFibre` (N1r of the split of
S1, #1977). Instead of Serre's conditions `R₀` and `S₁`, the proof uses that a normal Noetherian
domain is the intersection of its localizations at the primes of height one
(H. Matsumura, *Commutative Ring Theory*, Cambridge, 1986, Theorem 11.5).

* `isReduced_quotient_span_singleton`: if `ϖ` generates the maximal ideal of `A_P` for every prime
  `P ∋ ϖ` of height one of a normal Noetherian domain `A`, then `A/ϖ` is reduced.
* `isReduced_tensorProduct_of_ker_eq_maximalIdeal`: for `O` a local ring with perfect
  residue field and maximal ideal `ϖ O`, if `A/ϖ` is reduced, then so is `A ⊗_O κ` for every
  `O → κ` to a field whose kernel is the maximal ideal.
* `NormalModel.exists_mul_eq_of_isComponentValuation`: on an affine chart `Spec A` of a normal
  model, `ϖ` generates the maximal ideal of `A_P` at the generic point `P` of a component of the
  special fibre whose valuation has ramification index `1`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped TensorProduct

section Algebra

/-- Let `A` be a normal Noetherian domain and `ϖ ∈ A`, `ϖ ≠ 0`. Suppose that `P A_P = ϖ A_P` for
every prime `P ∋ ϖ` of height one: every `a ∈ P` has a multiple `d a ∈ ϖ A` with `d ∉ P`. Then
`A/ϖ` is reduced. For if `aⁿ ∈ ϖ A`, then `a/ϖ` lies in `A_P` for every `P` of height one, so in
`A` (Matsumura, *Commutative Ring Theory*, Theorem 11.5). -/
theorem isReduced_quotient_span_singleton {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] {ϖ : A} (h0 : ϖ ≠ 0)
    (h : ∀ P : Ideal A, P.IsPrime → P.height = 1 → ϖ ∈ P →
      ∀ a ∈ P, ∃ d ∉ P, ∃ n, d * a = ϖ * n) :
    IsReduced (A ⧸ Ideal.span {ϖ}) := by
  rw [← Ideal.isRadical_iff_quotient_reduced]
  rintro a ⟨n, hn⟩
  let L := FractionRing A
  have hϖ : algebraMap A L ϖ ≠ 0 := by simpa using h0
  have key : ∃ b : A, algebraMap A L b = algebraMap A L a / algebraMap A L ϖ := by
    refine (OAI.NumericalDimensionOne.normal_domain_height_one_criterion _).2 fun P hP hP1 ↦ ?_
    by_cases hm : ϖ ∈ P
    · have haP : a ∈ P := hP.mem_of_pow_mem n
        ((Ideal.span_singleton_le_iff_mem P).2 hm hn)
      obtain ⟨d, hd, m, hdm⟩ := h P hP hP1 hm a haP
      refine ⟨d, hd, m, ?_⟩
      rw [mul_div_assoc', div_eq_iff hϖ, ← map_mul, ← map_mul, hdm, mul_comm]
    · exact ⟨ϖ, hm, a, mul_div_cancel₀ _ hϖ⟩
  obtain ⟨b, hb⟩ := key
  rw [eq_div_iff hϖ, ← map_mul] at hb
  exact Ideal.mem_span_singleton'.2 ⟨b, IsFractionRing.injective A L hb⟩

/-- Let `O` be a local ring with perfect residue field `k` and maximal ideal `ϖ O`, and `A` an
`O`-algebra with `A/ϖ` reduced. Then `A ⊗_O κ = (A/ϖ) ⊗_k κ` is reduced for every field `κ` over
`O` such that the kernel of `O → κ` is the maximal ideal. -/
theorem isReduced_tensorProduct_of_ker_eq_maximalIdeal {O A κ : Type*} [CommRing O]
    [IsLocalRing O] [PerfectField (ResidueField O)] [CommRing A] [Algebra O A] [Field κ]
    [Algebra O κ] (hκ : RingHom.ker (algebraMap O κ) = maximalIdeal O) {ϖ : O}
    (hϖ : maximalIdeal O = Ideal.span {ϖ})
    (hA : IsReduced (A ⧸ Ideal.span {algebraMap O A ϖ})) : IsReduced (A ⊗[O] κ) := by
  let k := ResidueField O
  let : Algebra k κ := (Ideal.Quotient.lift (maximalIdeal O) (algebraMap O κ)
    fun a ha ↦ by rwa [← RingHom.mem_ker, hκ]).toAlgebra
  have : IsScalarTower O k κ := .of_algebraMap_eq fun _ ↦ rfl
  have e₁ : (k ⊗[O] A) ≃+* A ⧸ Ideal.span {algebraMap O A ϖ} :=
    ((Algebra.TensorProduct.comm O k A).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (maximalIdeal O)).symm.toRingEquiv).trans
      (Ideal.quotEquivOfEq (by rw [hϖ, Ideal.map_span, Set.image_singleton]))
  have : IsReduced (k ⊗[O] A) := isReduced_of_injective e₁ e₁.injective
  have e₂ : κ ⊗[k] (k ⊗[O] A) ≃+* A ⊗[O] κ :=
    (Algebra.TensorProduct.cancelBaseChange O k k κ A).toRingEquiv.trans
      (Algebra.TensorProduct.comm O κ A).toRingEquiv
  exact isReduced_of_injective e₂.symm e₂.symm.injective

end Algebra

/-- Let `j : Spec S → Y` be an open immersion, `S` a domain, and `φ : Spec v → Y` a morphism from
the spectrum of a local ring that induces an isomorphism `𝒪_{Y,ξ} → v` at the image `ξ = j(ζ)` of
the closed point. Then `φ` comes from an injective ring map `α : S → v` that makes `v` the
localization of `S` at `ζ`. -/
theorem exists_ringHom_of_isIso_stalkMap {S v : Type} [CommRing S] [IsDomain S] [CommRing v]
    [IsLocalRing v] {Y : Scheme.{0}} (j : Spec (.of S) ⟶ Y) [IsOpenImmersion j]
    (φ : Spec (.of v) ⟶ Y) (hφ : IsIso (φ.stalkMap (closedPoint v))) (ζ : Spec (.of S))
    (hζ : j.base ζ = φ.base (closedPoint v)) :
    ∃ α : S →+* v, Spec.map (CommRingCat.ofHom α) ≫ j = φ ∧ Function.Injective α ∧
      ∀ w : v, ∃ n d : S, d ∉ ζ.asIdeal ∧ w * α d = α n := by
  -- the image of `φ` lies in the chart, as every point of `Spec v` specializes to the closed point
  have hr : Set.range φ ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    exact ((specializes_closedPoint y).map φ.continuous).mem_open j.isOpenEmbedding.isOpen_range
      ⟨ζ, hζ⟩
  let α : CommRingCat.of S ⟶ CommRingCat.of v := Spec.preimage (IsOpenImmersion.lift j φ hr)
  have hα : Spec.map α ≫ j = φ := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  clear_value α
  subst hα
  obtain rfl : ζ = PrimeSpectrum.comap α.hom (closedPoint v) := j.isOpenEmbedding.injective hζ
  have h1 : IsIso ((Spec.map α).stalkMap (closedPoint v)) := by
    have h := Scheme.Hom.stalkMap_comp (Spec.map α) j (closedPoint v)
    rw [h] at hφ
    exact (isIso_comp_left_iff (j.stalkMap (Spec.map α (closedPoint v))) _).1 hφ
  let l := Localization.localRingHom ((closedPoint v).comap α.hom).asIdeal
    (closedPoint v).asIdeal α.hom rfl
  have hl : Function.Bijective l := by
    have : IsIso (CommRingCat.ofHom l) :=
      ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
        (Scheme.arrowStalkMapSpecIso α (closedPoint v))).1 h1
    exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom l)
  have hlα (r : S) : l (algebraMap _ _ r) = algebraMap _ _ (α.hom r) :=
    Localization.localRingHom_to_map _ _ _ rfl r
  have hv : Function.Injective (algebraMap v (Localization.AtPrime (closedPoint v).asIdeal)) :=
    (IsLocalization.atUnits v (closedPoint v).asIdeal.primeCompl
      fun _ hx ↦ of_not_not hx).injective
  have hS : Function.Injective (algebraMap S
      (Localization.AtPrime ((closedPoint v).comap α.hom).asIdeal)) :=
    IsLocalization.injective _ (M := ((closedPoint v).comap α.hom).asIdeal.primeCompl)
      (le_nonZeroDivisors_of_noZeroDivisors fun h0 ↦ h0 (Ideal.zero_mem _))
  refine ⟨α.hom, rfl, fun x y hxy ↦ hS (hl.1 ?_), fun w ↦ ?_⟩
  · rw [hlα, hlα, hxy]
  · obtain ⟨t, ht⟩ := hl.2 (algebraMap _ _ w)
    obtain ⟨⟨n, d⟩, h⟩ :=
      IsLocalization.surj ((closedPoint v).comap α.hom).asIdeal.primeCompl t
    refine ⟨n, d, d.2, hv ?_⟩
    have := congrArg l h
    rwa [map_mul, ht, hlα, hlα, ← map_mul] at this

namespace SmoothProjCurve.NormalModel

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- A morphism `φ : Spec v → 𝒳` that extends the generic point `Spec F → 𝒳` lies over a ring map
`ψ : O → v` that is the restriction of `K → F`. -/
theorem exists_ringHom_of_extends (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    {v : ValuationSubring F} {φ : Spec (.of v) ⟶ 𝒳.sch.left}
    (hφ : Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ φ = 𝒳.genericPoint η) :
    ∃ ψ : O →+* v, φ ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom ψ) ∧
      ∀ a, (ψ a : F) = algebraMap K F a := by
  let ψ : CommRingCat.of O ⟶ CommRingCat.of v := Spec.preimage (φ ≫ 𝒳.sch.hom)
  have hψ : Spec.map ψ = φ ≫ 𝒳.sch.hom := Spec.map_preimage _
  refine ⟨ψ.hom, hψ.symm, fun a ↦ ?_⟩
  have h1 : 𝒳.generic.inv.left ≫ pullback.snd 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K))) = X.toOver.hom := Over.w 𝒳.generic.inv
  have h2 : η.left ≫ X.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K F)) := Over.w η
  have h : ψ ≫ CommRingCat.ofHom (algebraMap v F) =
      CommRingCat.ofHom (algebraMap O K) ≫ CommRingCat.ofHom (algebraMap K F) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, ← Category.assoc, hφ, genericPoint, Category.assoc, Category.assoc,
      pullback.condition, reassoc_of% h1, reassoc_of% h2, Spec.map_comp]
  exact congrArg (fun k : CommRingCat.of O ⟶ CommRingCat.of F ↦ k.hom a) h

/-- Let `Spec S → 𝒳` be an affine chart of a normal model, `S` a domain, `ζ` a point of the chart
whose image is the generic point of a component of the special fibre, and suppose that the
valuation `v` of the component has ramification index `1`. If `ϖ` generates the maximal ideal of
`O`, then it generates the maximal ideal of `S_ζ = v`: every `a ∈ ζ` has a multiple `d a ∈ ϖ S`
with `d ∉ ζ`. -/
theorem exists_mul_eq_of_isComponentValuation (𝒳 : X.NormalModel O) {S : Type} [CommRing S]
    [IsDomain S] [Algebra O S] (j : Spec (.of S) ⟶ 𝒳.sch.left) [IsOpenImmersion j]
    (hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap O S)))
    (η : SAV.spec K F ⟶ X.toOver) {v : ValuationSubring F} (ζ : Spec (.of S))
    (hv : 𝒳.IsComponentValuation η v (j.base ζ))
    (he : ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c))
    {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ}) {a : S} (ha : a ∈ ζ.asIdeal) :
    ∃ d ∉ ζ.asIdeal, ∃ n, d * a = algebraMap O S ϖ * n := by
  obtain ⟨-, φ, hφ, hξ, hiso⟩ := hv
  obtain ⟨ψ, hψ, hψF⟩ := 𝒳.exists_ringHom_of_extends η hφ
  obtain ⟨α, hα, hαi, hαs⟩ := exists_ringHom_of_isIso_stalkMap j φ hiso ζ hξ.symm
  -- `α` is a map of `O`-algebras
  have hαψ (r : O) : α (algebraMap O S r) = ψ r := by
    have h : CommRingCat.ofHom (algebraMap O S) ≫ CommRingCat.ofHom α = CommRingCat.ofHom ψ :=
      Spec.map_injective (by rw [Spec.map_comp, ← hj, ← Category.assoc, hα, hψ])
    exact congrArg (fun k : CommRingCat.of O ⟶ CommRingCat.of v ↦ k.hom r) h
  -- `a` is a nonunit of `v`
  have hmem : α a ∈ maximalIdeal v := by
    have h : (Spec.map (CommRingCat.ofHom α)).base (closedPoint v) = ζ := by
      apply j.isOpenEmbedding.injective
      refine Eq.trans ?_ hξ
      exact congrArg (fun f ↦ f.base (closedPoint v)) hα
    rw [← h] at ha
    exact ha
  -- `a = ϖ w` in `v`
  obtain ⟨w, hw⟩ : ∃ w : v, α a = ψ ϖ * w := by
    by_cases h0 : α a = 0
    · exact ⟨0, by rw [h0, mul_zero]⟩
    obtain ⟨c, hc⟩ := he (α a) fun h ↦ h0 (Subtype.ext h)
    have hlt : v.valuation (algebraMap K F c) < 1 := by
      rw [← hc]
      exact (v.valuation_lt_one_iff _).1 hmem
    have hcO : c ∈ O := by
      by_contra hcO
      have hinv : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hcO
      have h1 : v.valuation (algebraMap K F c⁻¹) ≤ 1 := by
        rw [← hψF ⟨c⁻¹, hinv⟩]
        exact v.valuation_le_one _
      have hc0 : c ≠ 0 := fun h ↦ hcO (h ▸ O.zero_mem)
      have : v.valuation (algebraMap K F c) * v.valuation (algebraMap K F c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
      exact (mul_lt_one_of_lt_of_le hlt h1).ne this
    have hcm : (⟨c, hcO⟩ : O) ∈ maximalIdeal O := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have := (v.valuation_eq_one_iff _).1 (hu.map ψ)
      rw [hψF] at this
      exact hlt.ne this
    rw [hϖ, Ideal.mem_span_singleton'] at hcm
    obtain ⟨b, hb⟩ := hcm
    have hle : v.valuation (α a) ≤ v.valuation (ψ ϖ) := by
      have : (algebraMap K F c) = (ψ b : F) * ψ ϖ := by
        rw [hψF, hψF, ← map_mul]
        exact congrArg (fun r : O ↦ algebraMap K F r) hb.symm
      rw [hc, this, map_mul]
      exact mul_le_of_le_one_left' (v.valuation_le_one _)
    obtain ⟨w, hw⟩ := (v.valuation_le_iff _ _).1 hle
    exact ⟨w, Subtype.ext ((mul_comm (ψ ϖ : F) w).trans hw).symm⟩
  obtain ⟨n, d, hd, hnd⟩ := hαs w
  refine ⟨d, hd, n, hαi ?_⟩
  rw [map_mul, map_mul, hαψ, hw, ← hnd]
  ring

/-- If a height one prime of a chart `Spec S → 𝒳`, `S` a domain, contains the image of a
generator `ϖ ≠ 0` of the maximal ideal of `O`, it is the generic point of a component of the
special fibre. -/
theorem isComponentPoint_of_height_eq_one (𝒳 : X.NormalModel O) {S : Type} [CommRing S]
    [IsDomain S] [Algebra O S] (j : Spec (.of S) ⟶ 𝒳.sch.left) [IsOpenImmersion j]
    (hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap O S)))
    {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ}) (h0 : algebraMap O S ϖ ≠ 0)
    (ζ : Spec (.of S)) (hζ : ζ.asIdeal.height = 1) (hm : algebraMap O S ϖ ∈ ζ.asIdeal) :
    𝒳.IsComponentPoint (j.base ζ) := by
  have himg (z : Spec (.of S)) : 𝒳.sch.hom.base (j.base z) =
      PrimeSpectrum.comap (algebraMap O S) z := congrArg (fun f ↦ f.base z) hj
  refine ⟨?_, fun x hx hxζ ↦ ?_⟩
  · rw [himg]
    refine PrimeSpectrum.ext ?_
    refine ((maximalIdeal.isMaximal O).eq_of_le (Ideal.comap_ne_top _ ζ.2.ne_top) ?_).symm
    rw [hϖ, Ideal.span_singleton_le_iff_mem]
    exact hm
  · obtain ⟨z, rfl⟩ : x ∈ Set.range j.base :=
      hxζ.mem_open j.isOpenEmbedding.isOpen_range ⟨ζ, rfl⟩
    have hz : algebraMap O S ϖ ∈ z.asIdeal := by
      rw [himg] at hx
      have := congrArg PrimeSpectrum.asIdeal hx
      change ϖ ∈ (PrimeSpectrum.comap (algebraMap O S) z).asIdeal
      rw [this]
      change ϖ ∈ maximalIdeal O
      rw [hϖ]
      exact Ideal.mem_span_singleton_self ϖ
    rw [j.isOpenEmbedding.isInducing.specializes_iff] at hxζ
    have hle : z.asIdeal ≤ ζ.asIdeal := (PrimeSpectrum.le_iff_specializes z ζ).mpr hxζ
    congr 1
    refine PrimeSpectrum.ext (by_contra fun hne ↦ ?_)
    have : z.asIdeal.IsPrime := z.2
    have : ζ.asIdeal.IsPrime := ζ.2
    have : ζ.asIdeal.FiniteHeight := ⟨.inr (by simp [hζ])⟩
    have : z.asIdeal.FiniteHeight := Ideal.finiteHeight_of_le hle ζ.2.ne_top
    have h1 : z.asIdeal.height < 1 := hζ ▸ Ideal.height_strict_mono_of_isPrime
      (lt_of_le_of_ne hle hne)
    rw [Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot] at h1
    rw [h1] at hz
    exact h0 hz

/-- An affine chart `Spec S → 𝒳` of a normal model has normal `S`, if `S` is a domain. -/
theorem isIntegrallyClosed_of_isOpenImmersion (𝒳 : X.NormalModel O) {S : Type} [CommRing S]
    [IsDomain S] (j : Spec (.of S) ⟶ 𝒳.sch.left) [IsOpenImmersion j] : IsIntegrallyClosed S := by
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp ↦ ?_
  let z : Spec (.of S) := ⟨p, hp.isPrime⟩
  have e₁ : 𝒳.sch.left.presheaf.stalk (j.base z) ≃+* (Spec (.of S)).presheaf.stalk z :=
    (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv
  have e₂ : (Spec (.of S)).presheaf.stalk z ≃+* Localization.AtPrime p :=
    (Spec.stalkIso (.of S) z).commRingCatIsoToRingEquiv
  exact IsIntegrallyClosed.of_equiv (e₁.trans e₂)

/-- The theorem `NormalModel.isReduced_specialFibre` on an affine chart `Spec S → 𝒳`: if every
component of the special fibre has ramification index `1`, then `S/ϖ` is reduced. -/
theorem isReduced_quotient_of_isOpenImmersion [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    {S : Type} [CommRing S] [Algebra O S] (j : Spec (.of S) ⟶ 𝒳.sch.left) [IsOpenImmersion j]
    (hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap O S)))
    (η : SAV.spec K F ⟶ X.toOver)
    (he : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ v, 𝒳.IsComponentValuation η v ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c))
    {ϖ : O} (hϖ : Irreducible ϖ) : IsReduced (S ⧸ Ideal.span {algebraMap O S ϖ}) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · have := Ideal.Quotient.mk_surjective (I := Ideal.span {algebraMap O S ϖ}).subsingleton
    infer_instance
  have : Nonempty (Spec (.of S)) := inferInstanceAs (Nonempty (PrimeSpectrum S))
  have : IsIntegral (Spec (.of S)) := isIntegral_of_isOpenImmersion j
  have : IsDomain S := (affine_isIntegral_iff (.of S)).1 this
  have : IsLocallyNoetherian 𝒳.sch.left := LocallyOfFiniteType.isLocallyNoetherian 𝒳.sch.hom
  have : IsLocallyNoetherian (Spec (.of S)) := isLocallyNoetherian_of_isOpenImmersion j
  have : IsNoetherianRing S := isLocallyNoetherian_Spec.1 this
  have : IsIntegrallyClosed S := 𝒳.isIntegrallyClosed_of_isOpenImmersion j
  have : Module.Flat O S := by
    have h : Flat (Spec.map (CommRingCat.ofHom (algebraMap O S))) := hj ▸ inferInstance
    exact RingHom.flat_algebraMap_iff.1 ((HasRingHomProperty.Spec_iff (P := @Flat)).1 h)
  have h0 : algebraMap O S ϖ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective O S)]
    exact hϖ.ne_zero
  have hm : maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  refine isReduced_quotient_span_singleton h0 fun P hP hP1 hϖP a ha ↦ ?_
  obtain ⟨v, hv, hev⟩ := he _ (𝒳.isComponentPoint_of_height_eq_one j hj hm h0 ⟨P, hP⟩ hP1 hϖP)
  exact 𝒳.exists_mul_eq_of_isComponentValuation j hj η ⟨P, hP⟩ hv hev hm ha

/-- **The special fibre of a normal model whose components have ramification index `1` is
reduced**, over a discrete valuation ring with perfect residue field
(`NormalModel.isReduced_specialFibre`, without its unused hypothesis on `η`). -/
theorem isReduced_fibre_of_ramification_eq_one [IsDiscreteValuationRing O]
    [PerfectField (ResidueField O)] (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (he : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ v, 𝒳.IsComponentValuation η v ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c))
    {κ : Type} [Field κ] (φ : O →+* κ) (hφ : RingHom.ker φ = maximalIdeal O) :
    IsReduced (𝒳.fibre φ).X := by
  change IsReduced (pullback 𝒳.sch.hom (Spec.map (CommRingCat.ofHom φ)))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let 𝒰 := 𝒳.sch.left.affineOpenCover
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := 𝒰.openCover.pullback₁ (pullback.fst _ _))
  intro i
  let S : CommRingCat := 𝒰.X i
  let j : Spec (.of S) ⟶ 𝒳.sch.left := 𝒰.f i
  have : IsOpenImmersion j := 𝒰.map_prop i
  let g : CommRingCat.of O ⟶ .of S := Spec.preimage (j ≫ 𝒳.sch.hom)
  let : Algebra O S := g.hom.toAlgebra
  let : Algebra O κ := φ.toAlgebra
  have hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap O S)) :=
    (Spec.map_preimage _).symm
  have hred : _root_.IsReduced (S ⊗[O] κ) :=
    isReduced_tensorProduct_of_ker_eq_maximalIdeal hφ hϖ.maximalIdeal_eq
      (𝒳.isReduced_quotient_of_isOpenImmersion j hj η he hϖ)
  have : IsReduced (Spec (.of (S ⊗[O] κ))) := inferInstance
  let e : pullback (pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom φ))) j ≅
      Spec (.of (S ⊗[O] κ)) :=
    pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso _ _ _ ≪≫
      pullback.congrHom hj rfl ≪≫ pullbackSpecIso O S κ
  have : IsReduced (pullback (pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom φ))) j) :=
    isReduced_of_isOpenImmersion e.hom
  exact this

end SmoothProjCurve.NormalModel

end SectionConjecture
