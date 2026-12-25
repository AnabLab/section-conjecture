import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The dimension of the special fibre of a proper flat curve over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`, and `X` an integral scheme, proper and
flat over `R`, whose generic fibre has dimension `1`. Then the special fibre has dimension `1`, over
every extension `κ` of the residue field (`topologicalKrullDim_specialFibre_eq_one`): Q. Liu,
*Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §4.4, Proposition 4.16, and §2.5,
Proposition 5.38.

* `≤`: on an affine chart `Spec S`, let `T` be the quotient of `k ⊗ S` by a prime. Elements of `S`
  whose images in `T` are algebraically independent over the residue field `k` are algebraically
  independent over `R`, since a relation can be divided by a power of the uniformizer until it is
  nonzero modulo the maximal ideal. So `dim T ≤ dim (K ⊗ S)`.
* `≥`: a non-generic point `x` of the generic fibre specializes to a point `y` of the special fibre,
  as `X` is proper. So `y` has height at least `2` in `X`, and `2 ≤ dim R + dim X_s`.
-/

open TensorProduct IsLocalRing

namespace SectionConjecture.Standard

/-- Elements of a torsion-free algebra `S` over a discrete valuation ring `R` are algebraically
independent over `R` if their images in an algebra over the residue field are so over that field. -/
theorem algebraicIndependent_of_residue {R k S T ι : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field k] [Algebra R k]
    (hk : RingHom.ker (algebraMap R k) = maximalIdeal R) [CommRing S] [IsDomain S] [Algebra R S]
    [FaithfulSMul R S] [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower R k T]
    (π : S →ₐ[R] T) {x : ι → S} (hx : AlgebraicIndependent k (π ∘ x)) :
    AlgebraicIndependent R x := by
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra h0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hC : ¬ IsUnit (MvPolynomial.C ϖ : MvPolynomial ι R) := fun h =>
    hϖ.not_isUnit (MvPolynomial.constantCoeff_C (σ := ι) ϖ ▸ h.map MvPolynomial.constantCoeff)
  obtain ⟨n, q, hq, rfl⟩ := WfDvdMonoid.max_power_factor' h0 hC
  have hϖ0 : algebraMap R S ϖ ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact hϖ.ne_zero
  have hq0 : MvPolynomial.aeval x q = 0 := by
    rw [map_mul, map_pow, MvPolynomial.aeval_C] at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hϖ0)
  have h1 : MvPolynomial.aeval (π ∘ x) (MvPolynomial.map (algebraMap R k) q) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    have := MvPolynomial.comp_aeval_apply (φ := π) (f := x) q
    rw [hq0, map_zero] at this
    exact this.symm
  have h2 := algebraicIndependent_iff.mp hx _ h1
  refine hq ((MvPolynomial.C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_)
  have h3 : algebraMap R k (q.coeff i) = 0 := by
    rw [← MvPolynomial.coeff_map, h2]; rfl
  rw [← RingHom.mem_ker, hk, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at h3
  exact h3

/-- Let `S` be a flat domain of finite type over the discrete valuation ring `R`. A domain that is a
quotient of the special fibre of `S` has dimension at most that of the generic fibre. -/
theorem ringKrullDim_le_of_residue {R K k S T : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field k] [Algebra R k]
    (hk : RingHom.ker (algebraMap R k) = maximalIdeal R) [CommRing S] [IsDomain S] [Algebra R S]
    [Module.Flat R S] [FaithfulSMul R S] [Algebra.FiniteType R S]
    [CommRing T] [IsDomain T] [Algebra k T] [Algebra R T]
    [IsScalarTower R k T] [Algebra.FiniteType k T] (π : S →ₐ[R] T) (hπ : Function.Surjective π) :
    ringKrullDim T ≤ ringKrullDim (K ⊗[R] S) := by
  let : Algebra S (K ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  have hM : Algebra.algebraMapSubmonoid S (nonZeroDivisors R) ≤ nonZeroDivisors S := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact nonZeroDivisors.ne_zero hr
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) (K ⊗[R] S) :=
    inferInstance
  have : IsDomain (K ⊗[R] S) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S) :=
    IsLocalization.injective (K ⊗[R] S) hM
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' k T
  obtain ⟨x, rfl⟩ : ∃ x : ι → S, y = π ∘ x :=
    ⟨fun i => (hπ (y i)).choose, funext fun i => (hπ (y i)).choose_spec.symm⟩
  have h1 := (algebraicIndependent_of_residue hk π hy.1).map' hinj
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have h2 := (h1.extendScalars K).lift_cardinalMk_le_trdeg
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg k T, TauCeti.ringKrullDim_eq_toNat_trdeg K (K ⊗[R] S)]
  have h3 := hy.lift_cardinalMk_eq_trdeg
  have h4 : Cardinal.lift (Algebra.trdeg K (K ⊗[R] S)) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mpr trdeg_lt_aleph0_of_finiteType
  have h5 := Cardinal.toNat_le_toNat h2 h4
  have h6 := congrArg Cardinal.toNat h3
  simp only [Cardinal.toNat_lift] at h5 h6
  rw [← h6]
  exact_mod_cast h5

/-- The dimension of a ring is bounded by those of its quotients by primes. -/
theorem ringKrullDim_le_of_forall_prime {A : Type*} [CommRing A] {d : WithBot ℕ∞}
    (h : ∀ P : Ideal A, P.IsPrime → ringKrullDim (A ⧸ P) ≤ d) : ringKrullDim A ≤ d := by
  rw [ringKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun P => ?_
  refine le_trans (le_of_eq ?_) (h P.asIdeal P.2)
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  rfl

/-- The dimension of the special fibre of an algebra of finite type over a local ring does not
change under extension of the residue field. -/
theorem ringKrullDim_tensor_eq {R κ S : Type*} [CommRing R] [IsLocalRing R] [Field κ] [Algebra R κ]
    (hκ : RingHom.ker (algebraMap R κ) = maximalIdeal R) [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] :
    ringKrullDim (κ ⊗[R] S) = ringKrullDim (ResidueField R ⊗[R] S) := by
  have : IsLocalHom (algebraMap R κ) := ⟨fun a ha => by
    by_contra h0
    have h1 : a ∈ maximalIdeal R := h0
    rw [← hκ] at h1
    exact ha.ne_zero h1⟩
  let : Algebra (ResidueField R) κ := (ResidueField.lift (algebraMap R κ)).toAlgebra
  have : IsScalarTower R (ResidueField R) κ := .of_algebraMap_eq fun _ => rfl
  rw [← TauCeti.ringKrullDim_tensorProduct_field_of_finiteType (k := ResidueField R) κ
    (ResidueField R ⊗[R] S)]
  exact (ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.cancelBaseChange R (ResidueField R) κ κ
    S).toRingEquiv).symm

/-- For a flat domain of finite type over a discrete valuation ring, the dimension of the special
fibre is at most that of the generic fibre. -/
theorem ringKrullDim_special_le_generic {R κ S : Type*} (K : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field κ] [Algebra R κ]
    (hκ : RingHom.ker (algebraMap R κ) = maximalIdeal R) [CommRing S] [IsDomain S] [Algebra R S]
    [Module.Flat R S] [Algebra.FiniteType R S] :
    ringKrullDim (κ ⊗[R] S) ≤ ringKrullDim (K ⊗[R] S) := by
  rw [ringKrullDim_tensor_eq hκ]
  have : FaithfulSMul R S := inferInstance
  refine ringKrullDim_le_of_forall_prime fun P _ => ?_
  let π : S →ₐ[R] (ResidueField R ⊗[R] S) ⧸ P :=
    (Ideal.Quotient.mkₐ R P).comp Algebra.TensorProduct.includeRight
  refine ringKrullDim_le_of_residue (k := ResidueField R) ker_residue π ?_
  refine (Ideal.Quotient.mk_surjective).comp ?_
  exact Algebra.TensorProduct.includeRight_surjective (S := ResidueField R) S residue_surjective

/-- If a prime over the maximal ideal of the discrete valuation ring `R` ends a chain of three
primes of `S`, the special fibre of `S` has dimension at least `1`. -/
theorem one_le_ringKrullDim_special {R κ S : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field κ] [Algebra R κ]
    (hκ : RingHom.ker (algebraMap R κ) = maximalIdeal R) [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] {P₀ P₁ P₂ : PrimeSpectrum S} (h₁ : P₀ < P₁) (h₂ : P₁ < P₂)
    (h : P₂.asIdeal.comap (algebraMap R S) = maximalIdeal R) : 1 ≤ ringKrullDim (κ ⊗[R] S) := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have : P₂.asIdeal.LiesOver (maximalIdeal R) := ⟨h.symm⟩
  have h3 := Ideal.height_le_height_add_ringKrullDim_fiber (maximalIdeal R) P₂.asIdeal
  have h4 : ringKrullDim ((maximalIdeal R).Fiber S) = ringKrullDim (κ ⊗[R] S) := by
    rw [ringKrullDim_tensor_eq hκ]
    exact ringKrullDim_tensor_eq (κ := (maximalIdeal R).ResidueField)
      (Ideal.ker_algebraMap_residueField _)
  rw [h4] at h3
  have h5 : (2 : ℕ∞) ≤ P₂.asIdeal.height := by
    rw [PrimeSpectrum.height_eq_orderHeight]
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ Order.height P₀ + 1 + 1 := by gcongr; exact zero_le
      _ ≤ Order.height P₁ + 1 := by gcongr; exact Order.height_add_one_le h₁
      _ ≤ _ := Order.height_add_one_le h₂
  have h6 : ((maximalIdeal R).height : WithBot ℕ∞) ≤ 1 := by
    rw [← IsDiscreteValuationRing.ringKrullDim_eq_one R]
    exact Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top inferInstance)
  have h7 : (2 : WithBot ℕ∞) ≤ 1 + ringKrullDim (κ ⊗[R] S) :=
    (WithBot.coe_le_coe.mpr h5).trans (h3.trans (by gcongr))
  generalize ringKrullDim (κ ⊗[R] S) = d at h7
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h7 (by simp)
  | coe d =>
    have h8 : (1 + 1 : ℕ∞) ≤ 1 + d := by
      rw [one_add_one_eq_two]; exact WithBot.coe_le_coe.mp h7
    exact_mod_cast (ENat.add_le_add_iff_left ENat.one_ne_top).mp h8

section Scheme

open CategoryTheory Limits AlgebraicGeometry

universe u

/-- The dimension of the fibre product of `Spec S` and `Spec A` over `Spec R` is that of `A ⊗ S`. -/
theorem topologicalKrullDim_pullback_Spec {R : Type u} [CommRing R] (A S : Type u) [CommRing A]
    [CommRing S] [Algebra R A] [Algebra R S] (g : Spec (.of S) ⟶ Spec (.of R))
    (hg : Spec.map (CommRingCat.ofHom (algebraMap R S)) = g) :
    topologicalKrullDim (pullback g
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) : Scheme.{u}) = ringKrullDim (A ⊗[R] S) := by
  subst hg
  rw [(pullbackSpecIso R S A).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm R S A).toRingEquiv)

/-- The special fibre of an integral scheme, proper and flat over a discrete valuation ring `R`,
with generic fibre of dimension `1`, has dimension `1` over every extension `κ` of the residue
field. -/
theorem topologicalKrullDim_specialFibre_eq_one {R K κ : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field κ] [Algebra R κ]
    (hκ : RingHom.ker (algebraMap R κ) = maximalIdeal R) {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f]
    (hd : topologicalKrullDim
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme.{u}) = 1) :
    topologicalKrullDim
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R κ))) : Scheme.{u}) = 1 := by
  obtain ⟨𝒰⟩ : Nonempty (Scheme.AffineOpenCover.{u} X) := ⟨X.affineOpenCover⟩
  have hS (i : 𝒰.I₀) : ∃ _ : Algebra R (𝒰.X i),
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒰.X i))) = 𝒰.f i ≫ f := by
    obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = 𝒰.f i ≫ f := ⟨_, Spec.map_preimage _⟩
    exact ⟨φ.hom.toAlgebra, hφ⟩
  choose a ha using hS
  have hft (i : 𝒰.I₀) : Algebra.FiniteType R (𝒰.X i) :=
    RingHom.finiteType_algebraMap.mp <| (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap R (𝒰.X i)))).mp (ha i ▸ inferInstance)
  have hfl (i : 𝒰.I₀) : Module.Flat R (𝒰.X i) :=
    RingHom.flat_algebraMap_iff.mp <| (HasRingHomProperty.Spec_iff (P := @Flat)
      (φ := CommRingCat.ofHom (algebraMap R (𝒰.X i)))).mp (ha i ▸ inferInstance)
  have hdim (A : Type u) [CommRing A] [Algebra R A] : topologicalKrullDim
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) : Scheme.{u}) =
        ⨆ i, ringKrullDim (A ⊗[R] 𝒰.X i) := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover
      (Scheme.Pullback.openCoverOfLeft 𝒰.openCover f _)]
    exact iSup_congr fun (i : 𝒰.I₀) => topologicalKrullDim_pullback_Spec A _ (𝒰.f i ≫ f) (ha i)
  apply le_antisymm
  · rw [← hd, hdim, hdim]
    refine iSup_mono fun i => ?_
    rcases subsingleton_or_nontrivial (𝒰.X i) with h | h
    · have : Subsingleton (κ ⊗[R] 𝒰.X i) := inferInstance
      rw [ringKrullDim_eq_bot_of_subsingleton]
      exact bot_le
    · have : Nonempty (Spec (𝒰.X i)) := inferInstance
      have : IsIntegral (Spec (𝒰.X i)) := isIntegral_of_isOpenImmersion (𝒰.f i)
      have : IsDomain (𝒰.X i) := (affine_isIntegral_iff _).mp this
      exact ringKrullDim_special_le_generic K hκ
  · -- the generic fibre has a non-generic point `x`, which specializes to the special fibre
    let j := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    let ηR : Spec (.of R) := (⟨⊥, inferInstance⟩ : PrimeSpectrum R)
    have hj (x) : f (j x) = ηR := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      refine PrimeSpectrum.ext ?_
      have h0 : (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))) x) =
        (⟨⊥, inferInstance⟩ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
      rw [h0]
      exact (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun a ha => by simpa using ha
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
      TauCeti.isOpenImmersion_Spec_map_fractionRing R K
    have hnt : Nontrivial (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
        Scheme.{u}) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have := topologicalKrullDim_zero_of_discreteTopology
        (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme.{u})
      rw [hd] at this
      exact absurd this (by norm_num)
    obtain ⟨x, hx⟩ : ∃ x, j x ≠ genericPoint X := by
      obtain ⟨x, y, hxy⟩ := hnt
      by_contra! h
      exact hxy (j.isOpenEmbedding.injective ((h x).trans (h y).symm))
    obtain ⟨y, hxy, hy⟩ := (Scheme.Hom.isClosedMap f).specializingMap
      (show f (j x) ⤳ closedPoint R by
        rw [hj]
        exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le)
    obtain ⟨i, P₂, hP₂⟩ : ∃ (i : 𝒰.I₀) (P : Spec (𝒰.X i)), 𝒰.f i P = y := 𝒰.openCover.exists_eq y
    have hr : IsOpen (Set.range (𝒰.f i)) := (𝒰.f i).isOpenEmbedding.isOpen_range
    obtain ⟨P₁, hP₁⟩ : j x ∈ Set.range (𝒰.f i) := hxy.mem_open hr ⟨P₂, hP₂⟩
    have hgen : genericPoint X ⤳ j x := genericPoint_specializes _
    obtain ⟨P₀, hP₀⟩ : genericPoint X ∈ Set.range (𝒰.f i) := hgen.mem_open hr ⟨P₁, hP₁⟩
    have hle {P Q : Spec (𝒰.X i)} (h : 𝒰.f i P ⤳ 𝒰.f i Q) (hne : 𝒰.f i P ≠ 𝒰.f i Q) :
        (show PrimeSpectrum (𝒰.X i) from P) < Q :=
      lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr
        ((𝒰.f i).isOpenEmbedding.isInducing.specializes_iff.mp h)) fun h => hne (h ▸ rfl)
    have h01 := hle (P := P₀) (Q := P₁) (hP₀ ▸ hP₁ ▸ hgen) (hP₀ ▸ hP₁ ▸ hx.symm)
    have h12 := hle (P := P₁) (Q := P₂) (hP₁ ▸ hP₂ ▸ hxy) (by
      rw [hP₁]
      refine fun h => ?_
      have h1 : ηR = closedPoint R := (hj x).symm.trans ((congrArg f (h.trans hP₂)).trans hy)
      exact IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal h1).symm)
    have h3 : Spec.map (CommRingCat.ofHom (algebraMap R (𝒰.X i))) P₂ = closedPoint R := by
      rw [ha, Scheme.Hom.comp_apply]
      exact (congrArg f hP₂).trans hy
    rw [hdim]
    exact (one_le_ringKrullDim_special hκ h01 h12 (congrArg PrimeSpectrum.asIdeal h3)).trans
      (le_iSup (fun i => ringKrullDim (κ ⊗[R] 𝒰.X i)) i)

end Scheme

end SectionConjecture.Standard
