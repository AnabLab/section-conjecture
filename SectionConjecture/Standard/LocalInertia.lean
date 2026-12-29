import SectionConjecture.Standard.SpecializationKernel
import SectionConjecture.Standard.BranchPurity
import SectionConjecture.Standard.EtaleInertia
import SectionConjecture.Standard.InertiaFieldUnramified
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Etale.Locus
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSource.PolynomialGeometry
import StacksFrontier.AlgebraicGeometry.Scheme.SpecStalkHeight
import StacksFrontier.RingTheory.RegularRing.GlobalDimension
import TauCeti.AlgebraicGeometry.Scheme.RegularLocalRing

/-!
# Inertia of a valuation dominating a regular local ring

Let `B` be a regular local domain whose fraction field `L` has characteristic zero, and `W` a
valuation ring of an algebraic closure `C` of `L` containing `B`. The inertia group of `W` lies in
every closed subgroup of `Gal(C/L)` containing the inertia groups of all valuation rings of `C`
centred at height-one primes of `B` (`inertiaIn_le_of_height_one`).

Let `M / L` be a finite Galois subextension fixed by those inertia groups. The integral closure
`B'` of `B` in `M` is étale over `B` at the primes of height at most one: at the generic point
since `M / L` is separable, and at a height-one prime `P` by the DVR criterion for `B_P`, whose
hypothesis is checked by lifting inertia from `M` to `C`. Purity of the branch locus extends the
cover over the étale locus to a finite étale cover of `Spec B`, and `inertia_fixes_of_finite_etale`
shows that inertia at `W` fixes its generic point, that is `M` (`fixes_of_isEtaleAt`). The
infinite Galois correspondence then gives the inclusion.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped Pointwise

namespace LocalInertia

/-! ### Commutative algebra -/

/-- If the integral closure of `B_P` in `M` is formally étale over `B_P`, the integral closure of
`B` in `M` is étale over `B` at every prime above `P`. -/
theorem isEtaleAt_of_formallyEtale {B M : Type} [CommRing B] [Field M]
    [Algebra B M] [FaithfulSMul B M] (P : Ideal B) [P.IsPrime]
    [Algebra (Localization.AtPrime P) M] [IsScalarTower B (Localization.AtPrime P) M]
    [Algebra.FormallyEtale (Localization.AtPrime P)
      (integralClosure (Localization.AtPrime P) M)]
    (q : Ideal (integralClosure B M)) [q.IsPrime]
    (hq : q.comap (algebraMap B (integralClosure B M)) = P) :
    Algebra.IsEtaleAt B q := by
  let R := Localization.AtPrime P
  let B' := integralClosure B M
  let A := integralClosure R M
  let φ : B' →+* A :=
    { toFun := fun x => ⟨x.1, x.2.tower_top⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra B' A := φ.toAlgebra
  have : IsScalarTower B' A M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B B' A := IsScalarTower.of_algebraMap_eq fun b => by
    apply Subtype.ext
    rfl
  have hinj : Function.Injective (algebraMap B M) := FaithfulSMul.algebraMap_injective B M
  have : IsLocalization (Algebra.algebraMapSubmonoid M P.primeCompl) M := by
    refine IsLocalization.of_le_isUnit ?_
    rintro _ ⟨s, hs, rfl⟩
    refine IsUnit.mk0 _ fun h => hs ?_
    rw [(map_eq_zero_iff _ hinj).mp h]
    exact P.zero_mem
  have : IsLocalization (Algebra.algebraMapSubmonoid B' P.primeCompl) A :=
    IsLocalization.integralClosure (R := B) (S := M) (Rf := R) (Sf := M) P.primeCompl
  -- `B'_q` is a localization of `A`
  let T := Localization.AtPrime q
  have hle : Algebra.algebraMapSubmonoid B' P.primeCompl ≤ q.primeCompl := by
    rintro _ ⟨s, hs, rfl⟩ h
    exact hs (hq ▸ Ideal.mem_comap.mpr h)
  let : Algebra A T := IsLocalization.localizationAlgebraOfSubmonoidLe A T _ _ hle
  have : IsScalarTower B' A T :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A T _ _ hle
  have : IsLocalization (q.primeCompl.map (algebraMap B' A)) T :=
    IsLocalization.isLocalization_of_submonoid_le A T _ _ hle
  have : Algebra.FormallyEtale A T := .of_isLocalization (q.primeCompl.map (algebraMap B' A))
  let : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyEtale R T := .comp R A T
  have : Algebra.FormallyEtale B R := .of_isLocalization P.primeCompl
  have : IsScalarTower B R T := IsScalarTower.of_algebraMap_eq fun b => by
    have h1 : algebraMap R A (algebraMap B R b) = algebraMap B' A (algebraMap B B' b) :=
      Subtype.ext (IsScalarTower.algebraMap_apply B R M b).symm
    rw [IsScalarTower.algebraMap_apply B B' T]
    change _ = algebraMap A T (algebraMap R A (algebraMap B R b))
    rw [h1, ← IsScalarTower.algebraMap_apply B' A T]
  exact Algebra.FormallyEtale.comp B R T

/-- The integral closure of `B` in a finite separable extension of its fraction field is étale
over `B` at the zero ideal. -/
theorem isEtaleAt_bot {B L M : Type} [CommRing B] [IsDomain B] [Field L] [Field M]
    [Algebra B L] [IsFractionRing B L] [Algebra L M] [Algebra B M] [IsScalarTower B L M]
    [FiniteDimensional L M] [Algebra.IsSeparable L M] :
    Algebra.IsEtaleAt B (⊥ : Ideal (integralClosure B M)) := by
  let B' := integralClosure B M
  have : IsFractionRing B' M := integralClosure.isFractionRing_of_finite_extension L M
  have : Algebra.FormallyEtale B L := .of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallyEtale L M := .of_isSeparable L M
  have : Algebra.FormallyEtale B M := .comp B L M
  have hbot : (⊥ : Ideal B').primeCompl = nonZeroDivisors B' := by
    ext x
    simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have : IsLocalization (⊥ : Ideal B').primeCompl M := hbot ▸ inferInstance
  let e : Localization.AtPrime (⊥ : Ideal B') ≃ₐ[B'] M :=
    IsLocalization.algEquiv (⊥ : Ideal B').primeCompl _ M
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars B).symm

/-- The localization of a regular local domain at a height-one prime is a discrete valuation
ring. -/
theorem isDiscreteValuationRing_localization {L : Type} [Field L] (B : Subring L)
    [IsRegularLocalRing B] (P : Ideal B) [P.IsPrime] (hP : P.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  have : IsRegularRing B := ((IsLocalRing.isRegularRing_tfae (R := B)).out 1 3).mp
    (inferInstance : IsRegularLocalRing B)
  have hdim : ringKrullDim (Localization.AtPrime P) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, hP]
    rfl
  have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (Localization.AtPrime P)).mp
    inferInstance
  rw [hdim] at h
  exact IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp (by exact_mod_cast h)

/-! ### Valuations -/

/-- A valuation ring of an algebraic extension containing the base field is the whole field. -/
theorem eq_top_of_algebraMap_mem {K E : Type} [Field K] [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] (V : ValuationSubring E) (h : ∀ x : K, algebraMap K E x ∈ V) :
    V = ⊤ := by
  let : Algebra K V := ((algebraMap K E).codRestrict V.toSubring h).toAlgebra
  have : IsScalarTower K V E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine top_unique fun x _ => ?_
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((Algebra.IsIntegral.isIntegral (R := K) x).tower_top (A := V))
  exact hy ▸ y.2

/-- Every valuation subring extends to a larger field. -/
theorem exists_comap_eq {F Λ : Type} [Field F] [Field Λ] [Algebra F Λ] (A : ValuationSubring F) :
    ∃ w : ValuationSubring Λ, w.comap (algebraMap F Λ) = A := by
  obtain ⟨w, hw, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap F Λ).comp A.subtype)
  refine ⟨w, le_antisymm (fun x hx => ?_) fun x hx => hw ⟨x, hx⟩⟩
  by_contra hxA
  have hx' := (A.mem_or_inv_mem x).resolve_left hxA
  have hx0 : x ≠ 0 := fun h => hxA (h ▸ A.zero_mem)
  have hu : IsUnit (⟨x⁻¹, hx'⟩ : A) := by
    refine isUnit_of_map_unit (((algebraMap F Λ).comp A.subtype).codRestrict w.toSubring hw) _ ?_
    refine IsUnit.of_mul_eq_one ⟨algebraMap F Λ x, hx⟩ (Subtype.ext ?_)
    change algebraMap F Λ x⁻¹ * algebraMap F Λ x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hy' : x⁻¹ * (y : F) = 1 := congrArg Subtype.val hy
  exact hxA ((inv_mul_eq_one₀ hx0).mp hy' ▸ y.2)

/-- An automorphism of a finite Galois subextension `M` which preserves `V ∩ M` and acts trivially
on its residue field is the restriction of an element of the inertia group of `V`. -/
theorem exists_mem_inertiaIn_restrict {L C : Type} [Field L] [Field C] [Algebra L C]
    [IsGalois L C] (M : IntermediateField L C) [Normal L M] (V : ValuationSubring C)
    (ρ : Gal(M/L)) (h1 : ∀ x : M, (ρ x : C) ∈ V ↔ (x : C) ∈ V)
    (h2 : ∀ x : M, (x : C) ∈ V → (ρ x : C) - x ∈ V.nonunits) :
    ∃ τ ∈ inertiaIn L V, ∀ x : M, τ x = ρ x := by
  obtain ⟨τ₀, hτ₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := M) C ρ
  have hτ₀m (y : M) : τ₀ (y : C) = (ρ y : C) := by
    rw [← hτ₀]
    exact (AlgEquiv.restrictNormalHom_apply M τ₀ y).symm
  have hτ₀V (z : C) : τ₀ z ∈ V ↔ z ∈ τ₀⁻¹ • V := by
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def]
  have hcomap : V.comap (algebraMap M C) = (τ₀⁻¹ • V).comap (algebraMap M C) := by
    ext y
    change (y : C) ∈ V ↔ (y : C) ∈ τ₀⁻¹ • V
    rw [← hτ₀V, hτ₀m]
    exact (h1 y).symm
  obtain ⟨g, hg⟩ := exists_smul_eq_of_comap_eq hcomap
  set τ₁ : Gal(C/L) := τ₀ * g.restrictScalars L
  have hτ₁ (z : C) : τ₁ z ∈ V ↔ z ∈ V := by
    change τ₀ (g z) ∈ V ↔ _
    rw [hτ₀V, ← hg, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have hτ₁m (y : M) : τ₁ (y : C) = (ρ y : C) := by
    change τ₀ (g (algebraMap M C y)) = _
    rw [g.commutes]
    exact hτ₀m y
  obtain ⟨τ', hτ'I, hτ'M⟩ :=
    InertiaFieldUnramified.exists_mem_inertiaSubgroup_inv_mul_mem_fixingSubgroup_of_isGalois M V τ₁
      (InertiaFieldUnramified.mem_decompositionSubgroup_of_forall_iff hτ₁) fun z hz hzV ↦ by
      have h := h2 ⟨z, hz⟩ hzV
      rw [← hτ₁m ⟨z, hz⟩] at h
      exact h
  refine ⟨τ', ⟨τ', hτ'I, rfl⟩, fun y ↦ ?_⟩
  have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ'M (y : C) y.2
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at h
  change (τ' : Gal(C/L)) (y : C) = _
  rw [h, hτ₁m]

/-- Membership in the nonunits of a translate, for an element fixed by the translation. -/
theorem mem_nonunits_smul_iff {L C : Type} [Field L] [Field C] [Algebra L C]
    (V : ValuationSubring C) (g : Gal(C/L)) {x : C} (hx : g⁻¹ x = x) :
    x ∈ (g • V).nonunits ↔ x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, map_inv₀, hx]

/-! ### Purity -/

/-- Let `M / L` be a finite extension inside `C` such that the integral closure of `B` in `M` is
étale over `B` at all primes above primes of height at most one. Then every element of the inertia
group of a valuation ring `W ⊇ B` of `C` fixes `M`. This is purity of the branch locus
(`exists_finiteEtale_isPullback_of_codim_two`) followed by `inertia_fixes_of_finite_etale`. -/
theorem fixes_of_isEtaleAt {L C : Type} [Field L] [CharZero L] [Field C] [Algebra L C]
    (B : Subring L) [IsRegularLocalRing B] [IsFractionRing B L] (W : ValuationSubring C)
    (hB : ∀ b : B, algebraMap L C b.val ∈ W) (M : IntermediateField L C) [FiniteDimensional L M]
    [Algebra B M] [IsScalarTower B L M]
    (het : ∀ (q : Ideal (integralClosure B M)) [q.IsPrime],
      (q.comap (algebraMap B (integralClosure B M))).height ≤ 1 → Algebra.IsEtaleAt B q)
    (σ : Gal(C/L)) (hσ : σ ∈ inertiaIn L W) (x : M) : σ x = x := by
  classical
  have : IsDomain B := IsRegularLocalRing.isDomain B
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_isRegularLocalRing B
  have : IsRegularRing B := ((IsLocalRing.isRegularRing_tfae (R := B)).out 1 3).mp
    (inferInstance : IsRegularLocalRing B)
  have : Algebra.IsSeparable L M := Algebra.IsSeparable.of_integral L M
  let B' := integralClosure B M
  have : Module.Finite B B' := IsIntegralClosure.finite B L M B'
  have : Algebra.FinitePresentation B B' :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsFractionRing B' M := integralClosure.isFractionRing_of_finite_extension L M
  have hBM : Function.Injective (algebraMap B M) := by
    rw [IsScalarTower.algebraMap_eq B L M]
    exact (algebraMap L M).injective.comp (IsFractionRing.injective B L)
  have hinj : Function.Injective (algebraMap B B') := fun a b h =>
    hBM (congrArg Subtype.val h)
  -- the étale locus of `B'` over `B` and its image
  let Z : Set (PrimeSpectrum B') := (Algebra.etaleLocus B B')ᶜ
  have hZ : IsClosed Z := (Algebra.isOpen_etaleLocus (R := B) (A := B')).isClosed_compl
  let U₀ : Set (PrimeSpectrum B) := (PrimeSpectrum.comap (algebraMap B B') '' Z)ᶜ
  have hU₀ : IsOpen U₀ := (PrimeSpectrum.isClosedMap_comap_of_isIntegral
    (f := algebraMap B B') (algebraMap_isIntegral_iff.mpr inferInstance) Z hZ).isOpen_compl
  have hmemU : ∀ p : PrimeSpectrum B, p.asIdeal.height ≤ 1 → p ∈ U₀ := by
    rintro p hp ⟨y, hyZ, rfl⟩
    exact hyZ (het y.asIdeal hp)
  -- the morphism of spectra
  let X := Spec (CommRingCat.of B)
  let f : Spec (CommRingCat.of B') ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap B B'))
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let U : X.Opens := ⟨U₀, hU₀⟩
  have hfU (y : Spec (CommRingCat.of B')) (hy : f y ∈ U) : y ∈ Algebra.etaleLocus B B' := by
    by_contra h
    exact hy ⟨y, h, rfl⟩
  have hEt (y : Spec (CommRingCat.of B')) (hy : y ∈ Algebra.etaleLocus B B') : EtaleAt f y := by
    have : y.asIdeal.IsPrime := y.2
    have : Algebra.IsEtaleAt B y.asIdeal := hy
    obtain ⟨s, hs, hEs⟩ := Algebra.exists_etale_of_isEtaleAt (R := B) y.asIdeal
    let j : Spec (CommRingCat.of (Localization.Away s)) ⟶ Spec (CommRingCat.of B') :=
      Spec.map (CommRingCat.ofHom (algebraMap B' (Localization.Away s)))
    have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization s
    have hjf : Etale (j ≫ f) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hEs)
    have hy' : y ∈ Set.range (PrimeSpectrum.comap (algebraMap B' (Localization.Away s))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
      exact hs
    obtain ⟨y', hy'⟩ := hy'
    have h := etaleAt_of_open_precomp j f y' ((etale_iff_forall_etaleAt _).mp hjf y')
    rwa [show j y' = y from hy'] at h
  let r := f ∣_ U
  have : Etale r := (etale_iff_forall_etaleAt r).mpr fun y =>
    etaleAt_of_isPullback (isPullback_morphismRestrict f U).flip y (hEt _ (hfU _ y.2))
  have : IsRegularRing (CommRingCat.of B) := ‹IsRegularRing B›
  have hX (x : X) : IsRegularLocalRing (X.presheaf.stalk x) := inferInstance
  have hU (x : X) (hx : ringKrullDim (X.presheaf.stalk x) ≤ 1) : x ∈ U := by
    rw [ringKrullDim_stalk_spec] at hx
    exact hmemU x (by exact_mod_cast hx)
  obtain ⟨Y, q, _, _, j, hj⟩ := exists_finiteEtale_isPullback_of_codim_two hX U hU r
  -- the geometric generic point of `Spec B'`
  let ι : B' →+* C := (algebraMap M C).comp (algebraMap B' M)
  have hι : Function.Injective ι := (algebraMap M C).injective.comp Subtype.val_injective
  let g : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B') := Spec.map (CommRingCat.ofHom ι)
  have hg : Set.range g ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change f (g z) ∈ U
    apply hmemU
    have : z.asIdeal.IsPrime := z.2
    have hz : z.asIdeal = ⊥ := Ideal.eq_bot_of_prime z.asIdeal
    change ((z.asIdeal.comap ι).comap (algebraMap B B')).height ≤ 1
    rw [hz, Ideal.comap_bot_of_injective ι hι, Ideal.comap_bot_of_injective _ hinj,
      Ideal.height_bot]
    exact zero_le_one
  let y₀ := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι g hg
  have hy₀ : y₀ ≫ (f ⁻¹ᵁ U).ι = g := IsOpenImmersion.lift_fac _ _ _
  let φB : B →+* C := (algebraMap L C).comp B.subtype
  have hyq : (y₀ ≫ j) ≫ q = Spec.map (CommRingCat.ofHom φB) := by
    rw [Category.assoc, hj.w, morphismRestrict_ι, ← Category.assoc, hy₀, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext b
    change algebraMap M C (algebraMap B M b) = algebraMap L C b.val
    rw [IsScalarTower.algebraMap_apply B L M, ← IsScalarTower.algebraMap_apply L M C]
    rfl
  -- inertia fixes the lift
  obtain ⟨τ, hτ, rfl⟩ := hσ
  let bW : B →+* W := φB.codRestrict W.toSubring hB
  let s := Spec.map (CommRingCat.ofHom (τ : Gal(C/L)).toRingEquiv.toRingHom)
  have key : s ≫ y₀ ≫ j = y₀ ≫ j := by
    refine inertia_fixes_of_finite_etale W τ hτ (𝟙 X) q (y₀ ≫ j) bW ?_ ?_
    · rw [Category.comp_id, hyq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    · rw [hyq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext b
      exact (τ : Gal(C/L)).commutes _
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj.flip inferInstance
  have h2 : s ≫ y₀ = y₀ := (cancel_mono j).mp (by rw [Category.assoc]; exact key)
  have h3 : s ≫ g = g := by rw [← hy₀, ← Category.assoc, h2]
  rw [← Spec.map_comp] at h3
  have h4 := Spec.map_injective h3
  have h5 (b' : B') : (τ : Gal(C/L)) (ι b') = ι b' :=
    congrArg (fun φ : CommRingCat.of B' ⟶ CommRingCat.of C => φ.hom b') h4
  -- `M` is the fraction field of `B'`
  obtain ⟨a, d, -, rfl⟩ := IsFractionRing.div_surjective (A := B') x
  have e : ((algebraMap B' M a / algebraMap B' M d : M) : C) = ι a / ι d :=
    map_div₀ (algebraMap M C) _ _
  change (τ : Gal(C/L)) ((_ : M) : C) = _
  rw [e, map_div₀, h5 a, h5 d]

/-! ### Height-one primes -/

/-- Inertia at `W` fixes every finite Galois subextension `M` fixed by the inertia groups of all
valuation rings of `C` centred at height-one primes of `B`. -/
theorem fixes_of_height_one
    (hdvr : ∀ (R T E : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Field T] [Field E] [CharZero T] [Algebra R T] [IsFractionRing R T] [Algebra T E]
      [Algebra R E] [IsScalarTower R T E] [FiniteDimensional T E] [IsGalois T E],
      (∀ V : ValuationSubring E, (∀ r : R, algebraMap R E r ∈ V) → V ≠ ⊤ →
        ∀ σ : Gal(E / T), (∀ x : E, σ x ∈ V ↔ x ∈ V) →
          (∀ x : V, V.valuation (σ x.val - x.val) < 1) → σ = 1) →
      Algebra.Etale R (integralClosure R E))
    {L C : Type} [Field L] [CharZero L] [Field C] [Algebra L C] [IsAlgClosure L C]
    (B : Subring L) [IsRegularLocalRing B] [IsFractionRing B L] (W : ValuationSubring C)
    (hB : ∀ b : B, algebraMap L C b.val ∈ W) (M : IntermediateField L C)
    [FiniteDimensional L M] [IsGalois L M]
    (hM : ∀ (P : Ideal B), P.IsPrime → P.height = 1 → ∀ V : ValuationSubring C,
      (∀ b : B, algebraMap L C b.val ∈ V) →
        (∀ b : B, algebraMap L C b.val ∈ V.nonunits ↔ b ∈ P) →
          ∀ τ ∈ inertiaIn L V, ∀ x : M, τ x = x)
    (σ : Gal(C/L)) (hσ : σ ∈ inertiaIn L W) (x : M) : σ x = x := by
  classical
  have : IsDomain B := IsRegularLocalRing.isDomain B
  have : IsGalois L C := IsAlgClosure.isGalois L C
  let : Algebra B M := ((algebraMap L M).comp (algebraMap B L)).toAlgebra
  have : IsScalarTower B L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine fixes_of_isEtaleAt B W hB M (fun q _ hq => ?_) σ hσ x
  set P := q.comap (algebraMap B (integralClosure B M)) with hPdef
  have : P.IsPrime := Ideal.IsPrime.comap _
  by_cases h1 : P.height = 1
  swap
  · -- the zero ideal
    have h0 : P.height = 0 := by
      by_contra h0
      exact h1 (le_antisymm hq (Order.one_le_iff_ne_zero.mpr h0))
    have hP : P = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp h0
    have hq0 : q = ⊥ := Ideal.eq_bot_of_under_eq_bot hP
    subst hq0
    exact isEtaleAt_bot (L := L)
  -- a height-one prime
  let R := Localization.AtPrime P
  have : IsDiscreteValuationRing R := isDiscreteValuationRing_localization B P h1
  let : Algebra R L := IsLocalization.localizationAlgebraOfSubmonoidLe R L P.primeCompl
    (nonZeroDivisors B) P.primeCompl_le_nonZeroDivisors
  have : IsScalarTower B R L := IsLocalization.localization_isScalarTower_of_submonoid_le R L _ _
    P.primeCompl_le_nonZeroDivisors
  have : IsFractionRing R L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl R L
  let : Algebra R M := ((algebraMap L M).comp (algebraMap R L)).toAlgebra
  have : IsScalarTower R L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B R M := IsScalarTower.of_algebraMap_eq fun b => by
    change algebraMap L M (algebraMap B L b) = algebraMap L M (algebraMap R L (algebraMap B R b))
    rw [← IsScalarTower.algebraMap_apply B R L]
  have : FaithfulSMul B M := (faithfulSMul_iff_algebraMap_injective B M).mpr
    ((algebraMap L M).injective.comp (IsFractionRing.injective B L))
  suffices Algebra.Etale R (integralClosure R M) from isEtaleAt_of_formallyEtale P q rfl
  refine hdvr R L M fun V hRV hVtop ρ hρ1 hρ2 => ?_
  obtain ⟨V', hV'⟩ := exists_comap_eq (F := M) (Λ := C) V
  have hmemV (y : M) : (y : C) ∈ V' ↔ y ∈ V := by
    rw [← hV']
    rfl
  have hnuV (y : M) : (y : C) ∈ V'.nonunits ↔ y ∈ V.nonunits := by
    rw [← hV', FundamentalInequality.mem_nonunits_comap]
    rfl
  have hBM (b : B) : algebraMap L C b.val = ((algebraMap R M (algebraMap B R b) : M) : C) := by
    rw [← IsScalarTower.algebraMap_apply B R M]
    rfl
  have hcen1 (b : B) : algebraMap L C b.val ∈ V' := by
    rw [hBM, hmemV]
    exact hRV _
  -- the centre of `V` on `R` is its maximal ideal
  let ψ : R →+* V := (algebraMap R M).codRestrict V.toSubring hRV
  let 𝔭 : Ideal R := (maximalIdeal V).comap ψ
  have h𝔭 : 𝔭 = maximalIdeal R := by
    have : 𝔭.IsPrime := Ideal.IsPrime.comap ψ
    by_cases h0 : 𝔭 = ⊥
    · refine absurd (eq_top_of_algebraMap_mem (K := L) V fun y => ?_) hVtop
      obtain ⟨r, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) y
      have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
      have hdu : IsUnit (ψ d) := by
        by_contra h
        have hd𝔭 : d ∈ 𝔭 := (IsLocalRing.mem_maximalIdeal _).mpr h
        rw [h0, Ideal.mem_bot] at hd𝔭
        exact hd0 hd𝔭
      have hv : V.valuation (algebraMap R M d) = 1 := (V.valuation_eq_one_iff (ψ d)).mp hdu
      have hinv : (algebraMap R M d)⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, hv, inv_one]
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        div_eq_mul_inv]
      exact V.mul_mem _ _ (hRV r) hinv
    · exact IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime h0 this)
  have hcen2 (b : B) : algebraMap L C b.val ∈ V'.nonunits ↔ b ∈ P := by
    rw [hBM, hnuV, ← IsLocalization.AtPrime.to_map_mem_maximal_iff R P b, ← h𝔭, Ideal.mem_comap]
    exact ValuationSubring.coe_mem_nonunits_iff (A := V) (a := ψ (algebraMap B R b))
  -- lift `ρ` to the inertia group of `V'`
  obtain ⟨τ, hτ, hτρ⟩ := exists_mem_inertiaIn_restrict M V' ρ
    (fun y => by rw [hmemV, hmemV]; exact hρ1 y)
    (fun y hy => by
      rw [hmemV] at hy
      have h := hρ2 ⟨y, hy⟩
      rw [← ValuationSubring.mem_nonunits_iff, ← hnuV] at h
      exact h)
  have hfix := hM P inferInstance h1 V' hcen1 hcen2 τ hτ
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [AlgEquiv.one_apply, ← hτρ y, hfix y]

end LocalInertia

open LocalInertia

/-- Inertia of a valuation dominating a regular local domain is controlled by the
inertias at its height-one primes. The DVR criterion is supplied independently. -/
theorem inertiaIn_le_of_height_one
    (hdvr : ∀ (R T E : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Field T] [Field E] [CharZero T] [Algebra R T] [IsFractionRing R T] [Algebra T E]
      [Algebra R E] [IsScalarTower R T E] [FiniteDimensional T E] [IsGalois T E],
      (∀ V : ValuationSubring E, (∀ r : R, algebraMap R E r ∈ V) → V ≠ ⊤ →
        ∀ σ : Gal(E / T), (∀ x : E, σ x ∈ V ↔ x ∈ V) →
          (∀ x : V, V.valuation (σ x.val - x.val) < 1) → σ = 1) →
      Algebra.Etale R (integralClosure R E))
    {L C : Type} [Field L] [CharZero L] [Field C] [Algebra L C] [IsAlgClosure L C]
    (B : Subring L) [IsRegularLocalRing B]
    [IsFractionRing B L] (W : ValuationSubring C)
    (hB : ∀ b : B, algebraMap L C b.val ∈ W)
    (hc : ∀ b : B, algebraMap L C b.val ∈ W.nonunits ↔ b ∈ IsLocalRing.maximalIdeal B)
    (H : Subgroup Gal(C/L)) (hH : IsClosed (H : Set Gal(C/L)))
    (h1 : ∀ (P : Ideal B), P.IsPrime → P.height = 1 →
      ∀ V : ValuationSubring C, (∀ b : B, algebraMap L C b.val ∈ V) →
        (∀ b : B, algebraMap L C b.val ∈ V.nonunits ↔ b ∈ P) → inertiaIn L V ≤ H) :
    inertiaIn L W ≤ H := by
  classical
  have : IsGalois L C := IsAlgClosure.isGalois L C
  -- the inertia groups at height-one centres
  let S : Set Gal(C/L) := {τ | ∃ P : Ideal B, P.IsPrime ∧ P.height = 1 ∧
    ∃ V : ValuationSubring C, (∀ b : B, algebraMap L C b.val ∈ V) ∧
      (∀ b : B, algebraMap L C b.val ∈ V.nonunits ↔ b ∈ P) ∧ τ ∈ inertiaIn L V}
  have hSH : S ⊆ H := fun τ ⟨P, hP, hP1, V, hV1, hV2, hτ⟩ => h1 P hP hP1 V hV1 hV2 hτ
  have hSconj (τ : Gal(C/L)) (hτ : τ ∈ S) (g : Gal(C/L)) : g * τ * g⁻¹ ∈ S := by
    obtain ⟨P, hP, hP1, V, hV1, hV2, hτ⟩ := hτ
    have hfix (b : B) : g⁻¹ (algebraMap L C b.val) = algebraMap L C b.val :=
      AlgEquiv.commutes _ _
    refine ⟨P, hP, hP1, g • V, fun b => ?_, fun b => ?_, conj_mem_inertiaIn g hτ⟩
    · rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, hfix]
      exact hV1 b
    · rw [mem_nonunits_smul_iff V g (hfix b)]
      exact hV2 b
  let K₀ := Subgroup.normalClosure S
  have hK₀H : K₀ ≤ H := by
    refine (Subgroup.closure_le _).mpr fun x hx => ?_
    obtain ⟨τ, hτ, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    exact hSH (hSconj τ hτ g)
  let K := K₀.topologicalClosure
  have hKH : K ≤ H := K₀.topologicalClosure_minimal hK₀H hH
  have hKc : IsClosed (K : Set Gal(C/L)) := K₀.isClosed_topologicalClosure
  have hKn : K.Normal := Subgroup.is_normal_topologicalClosure K₀
  let F := IntermediateField.fixedField K
  have hF : F.fixingSubgroup = K := InfiniteGalois.fixingSubgroup_fixedField ⟨K, hKc⟩
  have : IsGalois L F := (InfiniteGalois.normal_iff_isGalois F).mp (hF ▸ hKn)
  intro σ hσ
  apply hKH
  rw [← hF]
  refine (IntermediateField.mem_fixingSubgroup_iff F σ).mpr fun x hx => ?_
  -- a finite Galois subextension of `F` containing `x`
  let M := FiniteGaloisIntermediateField.adjoin L {x}
  have hxM : x ∈ (M : IntermediateField L C) :=
    FiniteGaloisIntermediateField.subset_adjoin L _ rfl
  have hMF : (M : IntermediateField L C) ≤ F := by
    rw [FiniteGaloisIntermediateField.adjoin_val, IntermediateField.normalClosure_le_iff_of_normal,
      IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact hx
  refine fixes_of_height_one hdvr B W hB M.toIntermediateField ?_ σ hσ ⟨x, hxM⟩
  intro P hP hP1 V hV1 hV2 τ hτ y
  have hτK : τ ∈ K := K₀.le_topologicalClosure
    (Subgroup.subset_normalClosure ⟨P, hP, hP1, V, hV1, hV2, hτ⟩)
  rw [← hF] at hτK
  exact (IntermediateField.mem_fixingSubgroup_iff F τ).mp hτK y (hMF y.2)

end SectionConjecture.Standard
