import SectionConjecture.PartI.SpecialFibrePoints
import SectionConjecture.PartI.SpecialFibreStalk
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# The local ring at the generic point of a component of the special fibre

Let `O` be a discrete valuation ring with fraction field `K`.

* `exists_valuationSubring_of_isIntegrallyClosed`: let `Y` be an integral locally noetherian scheme
  over `O`, `ξ` a generic point of its special fibre such that `𝒪_{Y,ξ}` is normal, and
  `g : Spec F → Y` a flat monomorphism over `Spec K → Spec O`. Then `𝒪_{Y,ξ}` is a valuation ring
  `W` of `F` with `W ∩ K = O`. Its dimension is `1` by Krull's principal ideal theorem.
* `isFunctionField_residueField_of_isLocalization`: let `S` be a domain of finite type over `O`,
  whose fraction field `F` has transcendence degree `1` over `K`, and `B` the localization of `S` at
  a prime over the maximal ideal, with `B` a valuation ring. Then the residue field of `B`
  is a function field of one variable over that of `O`. The transcendence degree is at most `1`,
  since algebraically independent residues lift to algebraically independent elements. If it were
  `0`, then `S` would be quasi-finite over `O` at the prime, and hence at the generic point, by
  Zariski's main theorem; so `F` would be finite over `K`.
  `isFunctionField_residueField_of_isIso_stalkMap` is the version for schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti

namespace SectionConjecture.NormalModelStalk

section Algebra

/-- Let `B` be a discrete valuation ring over the local ring `R`, with `R → B` local and injective,
`R` not a field, and finite residue field extension. Then `B/𝔪_R B` is finite over `R`. -/
theorem finite_quotient_map_maximalIdeal {R B : Type*} [CommRing R] [IsLocalRing R] [CommRing B]
    [IsDomain B] [IsDiscreteValuationRing B] [Algebra R B] [IsLocalHom (algebraMap R B)]
    [FaithfulSMul R B] (hR : maximalIdeal R ≠ ⊥) [Module.Finite R (ResidueField B)] :
    Module.Finite R (B ⧸ (maximalIdeal R).map (algebraMap R B)) := by
  have h0 : (maximalIdeal R).map (algebraMap R B) ≠ ⊥ := by
    rwa [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R B)]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible h0 hϖ
  have hle : (maximalIdeal R).map (algebraMap R B) ≤ maximalIdeal B := by
    exact ((local_hom_TFAE (algebraMap R B)).out 1 3).mp ‹_›
  let f : (B ⧸ (maximalIdeal R).map (algebraMap R B)) →ₐ[R] ResidueField B :=
    Ideal.Quotient.factorₐ R hle
  refine Module.finite_of_surjective_of_ker_le_nilradical f
    (Ideal.Quotient.factor_surjective hle) (fun x hx => ?_) (IsNoetherian.noetherian _)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : x ∈ maximalIdeal B := Ideal.Quotient.eq_zero_iff_mem.mp hx
  rw [hϖ.maximalIdeal_eq] at hx'
  refine ⟨n, (map_pow _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)⟩
  rw [hn, ← Ideal.span_singleton_pow]
  exact Ideal.pow_mem_pow hx' n

/-- **The residue field at a component of the special fibre.** Let `S` be a domain of finite type
over the discrete valuation ring `R` with fraction field `K`, and `B` the localization of `S` at a
prime over the maximal ideal. Suppose that `B` is a valuation ring and that its fraction field `F`
has transcendence degree `1` over `K`. Then the residue field of `B` is a function field of one
variable over that of `R`. -/
theorem isFunctionField_residueField_of_isLocalization {R K S B F : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing S]
    [IsDomain S] [Algebra R S] [Algebra.FiniteType R S] (q : Ideal S) [q.IsPrime] [CommRing B]
    [IsDomain B] [ValuationRing B] [Algebra S B] [IsLocalization.AtPrime B q]
    [Algebra R B] [IsScalarTower R S B] [IsLocalHom (algebraMap R B)] [Field F] [Algebra B F]
    [IsFractionRing B F] [Algebra K F] [Algebra R F] [IsScalarTower R K F] [IsScalarTower R B F]
    (hF : Algebra.trdeg K F = 1) : IsFunctionField (ResidueField R) (ResidueField B) := by
  let : Algebra S F := ((algebraMap B F).comp (algebraMap S B)).toAlgebra
  have : IsScalarTower S B F := .of_algebraMap_eq' rfl
  have : IsScalarTower R S F := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R B F, IsScalarTower.algebraMap_apply R S B,
      ← IsScalarTower.algebraMap_apply S B F]
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).mpr <| by
    rw [IsScalarTower.algebraMap_eq R K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective R K)
  have hRB : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr <| by
    refine Function.Injective.of_comp (f := algebraMap B F) ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact FaithfulSMul.algebraMap_injective R F
  -- `B` is noetherian, hence a discrete valuation ring
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing q.primeCompl B inferInstance
  have hnf : ¬ IsField B := fun h => by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨c, hc⟩ := h.mul_inv_cancel
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr hϖ.ne_zero)
    exact hϖ.not_isUnit (isUnit_of_map_unit (algebraMap R B) ϖ (.of_mul_eq_one c hc))
  have hdvr : ValuationRing B ↔ IsDiscreteValuationRing B :=
    (IsDiscreteValuationRing.TFAE B hnf).out 2 1
  have : IsDiscreteValuationRing B := hdvr.mp ‹_›
  -- the transcendence degree is at most one
  have hle : Algebra.trdeg (ResidueField R) (ResidueField B) ≤ 1 :=
    (ValuationRing.trdeg_residueField_le (k := K) (F := F)).trans hF.le
  -- the residue field extension is finitely generated
  have : Algebra.EssFiniteType S B := .of_isLocalization B q.primeCompl
  have : Algebra.EssFiniteType R B := .comp R S B
  have : Algebra.EssFiniteType R (ResidueField B) := .comp R B (ResidueField B)
  have hess : Algebra.EssFiniteType (ResidueField R) (ResidueField B) := .of_comp R _ _
  rw [isFunctionField_iff_trdeg_eq_one]
  refine hle.antisymm (Cardinal.one_le_iff_ne_zero.mpr fun h0 => ?_)
  -- otherwise it is finite
  have halg := trdeg_eq_zero_iff.mp h0
  have : Module.Finite (ResidueField R) (ResidueField B) :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Module.Finite R (ResidueField B) := .trans (ResidueField R) _
  -- so `S` is quasi-finite at `q`
  have hq : q.under R = maximalIdeal R := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal B q, Ideal.under_under]
    exact (((local_hom_TFAE (algebraMap R B)).out 1 5).mp ‹_›)
  have := finite_quotient_map_maximalIdeal (R := R) (B := B)
    (IsDiscreteValuationRing.not_a_field R)
  have hw : Algebra.WeaklyQuasiFiniteAt R q := by
    rw [Algebra.weaklyQuasiFiniteAt_iff, hq]
    let e : Localization.AtPrime q ≃ₐ[R] B :=
      (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) B).restrictScalars R
    have hI : (maximalIdeal R).map (algebraMap R B) =
        ((maximalIdeal R).map (algebraMap R (Localization.AtPrime q))).map (e : _ →+* B) := by
      rw [Ideal.map_map]
      exact congrArg (Ideal.map · _) (RingHom.ext fun x => (e.commutes x).symm)
    exact (Algebra.QuasiFinite.iff_of_algEquiv (Ideal.quotientEquivAlg _ _ e hI)).mpr inferInstance
  have hq1 : Algebra.QuasiFiniteAt R q := .of_weaklyQuasiFiniteAt q
  -- and at the generic point
  have : Algebra.QuasiFinite R B := (Algebra.QuasiFinite.iff_of_algEquiv
    ((IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) B).restrictScalars R)).mp hq1
  have : Algebra.QuasiFinite R F := .of_isLocalization (nonZeroDivisors B)
  have : Algebra.QuasiFinite K F := .of_restrictScalars R K F
  have : Module.Finite K F := .of_quasiFinite
  exact one_ne_zero (hF.symm.trans (trdeg_eq_zero_iff.mpr inferInstance))

end Algebra

section Scheme

/-- **The local ring at a generic point of the special fibre is a valuation ring.** Let `Y` be an
integral locally noetherian scheme over the discrete valuation ring `O` of `K`, `ξ` a point of the
special fibre to which no other point of the special fibre specializes, with `𝒪_{Y,ξ}` normal, and
`g : Spec F → Y` a flat monomorphism over `Spec K → Spec O`. Then there is a valuation subring `W`
of `F` with `W ∩ K = O`, and `φ : Spec W → Y` that extends `g`, maps the closed point to `ξ` and
induces an isomorphism `𝒪_{Y,ξ} → W`. -/
theorem exists_valuationSubring_of_isIntegrallyClosed {K : Type} [Field K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O] {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (π : Y ⟶ Spec (.of O)) (ξ : Y) [IsIntegrallyClosed (Y.presheaf.stalk ξ)]
    (hξ : π.base ξ = closedPoint O) (hmin : ∀ x : Y, π.base x = closedPoint O → x ⤳ ξ → x = ξ)
    {F : Type} [Field F] [Algebra K F] (g : Spec (.of F) ⟶ Y) [Flat g] [Mono g]
    (hg : g ≫ π = Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K)))) :
    ∃ (W : ValuationSubring F) (φ : Spec (.of W) ⟶ Y), W.comap (algebraMap K F) = O ∧
      Spec.map (CommRingCat.ofHom (algebraMap W F)) ≫ φ = g ∧ φ.base (closedPoint W) = ξ ∧
      IsIso (φ.stalkMap (closedPoint W)) := by
  let B := Y.presheaf.stalk ξ
  -- the structure map `O → B`
  obtain ⟨a, ha⟩ := Spec.map_surjective (Y.fromSpecStalk ξ ≫ π)
  -- the map `ρ : B → F` induced by `g`
  have hgy := SpecialFibreStalk.base_closedPoint_eq_genericPoint g
  have hy : g (closedPoint F) ⤳ ξ := hgy ▸ (genericPoint_spec Y).specializes (Set.mem_univ ξ)
  let ψ := Scheme.stalkClosedPointTo g
  have hψ : Function.Bijective ψ := SpecialFibreStalk.bijective_of_mono _ hgy ψ (by
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    infer_instance)
  let ρ := Y.presheaf.stalkSpecializes hy ≫ ψ
  have hρ : Spec.map ρ ≫ Y.fromSpecStalk ξ = g := Scheme.specMap_stalkTo g hy
  let : Algebra B F := ρ.hom.toAlgebra
  have : IsFractionRing B F := by
    let := (Y.presheaf.stalkSpecializes hy).hom.toAlgebra
    have := SpecialFibreStalk.isFractionRing_stalkSpecializes hy hgy
    exact IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective ψ.hom hψ) fun b => rfl)
  have hOF (o : O) : ρ.hom (a.hom o) = algebraMap K F o := by
    have : Spec.map (a ≫ ρ) =
        Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))) := by
      rw [Spec.map_comp, ha, ← hg, ← hρ, Category.assoc]
    exact congrArg (fun f => f.hom o) (Spec.map_injective this)
  -- the maximal ideal of `B` is the only prime over the uniformizer
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h0 : a.hom ϖ ≠ 0 := fun h => by
    have := hOF ϖ
    rw [h, map_zero, eq_comm, map_eq_zero] at this
    exact hϖ.ne_zero (Subtype.ext this)
  have hbase (p : PrimeSpectrum B) : π.base ((Y.fromSpecStalk ξ).base p) =
      PrimeSpectrum.comap a.hom p := congrArg (fun f => f.base p) ha.symm
  have hprime (p : PrimeSpectrum B) (hp : a.hom ϖ ∈ p.asIdeal) : p = closedPoint B := by
    refine (Y.fromSpecStalk ξ).isEmbedding.injective ?_
    refine (hmin _ ?_ ?_).trans Scheme.fromSpecStalk_closedPoint.symm
    · rw [hbase]
      refine PrimeSpectrum.ext
        ((maximalIdeal.isMaximal O).eq_of_le (Ideal.comap_ne_top _ p.2.ne_top) ?_).symm
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
      exact hp
    · have h := (specializes_closedPoint p).map (Y.fromSpecStalk ξ).continuous
      rwa [show Y.fromSpecStalk ξ (closedPoint B) = ξ from Scheme.fromSpecStalk_closedPoint] at h
  have hmem : a.hom ϖ ∈ maximalIdeal B := by
    have h := hbase (closedPoint B)
    rw [show (Y.fromSpecStalk ξ).base (closedPoint B) = ξ from Scheme.fromSpecStalk_closedPoint,
      hξ] at h
    have h1 : ϖ ∈ (closedPoint O).asIdeal := hϖ.not_isUnit
    rw [h] at h1
    exact h1
  -- so `B` is a discrete valuation ring, by Krull's principal ideal theorem
  have hht : (maximalIdeal B).height ≤ 1 := by
    refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a.hom ϖ}) _
      ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).mpr hmem⟩, fun p hp _ => ?_⟩
    exact (congrArg PrimeSpectrum.asIdeal
      (hprime ⟨p, hp.1⟩ ((Ideal.span_singleton_le_iff_mem _).mp hp.2))).ge
  have hnf : ¬ IsField B := fun h => h0 (by
    have := (isField_iff_maximalIdeal_eq.mp h) ▸ hmem
    exact this)
  have hdvr : IsDiscreteValuationRing B := by
    have h4 : IsIntegrallyClosed B ∧ ∃! P : Ideal B, P ≠ ⊥ ∧ P.IsPrime := by
      refine ⟨inferInstance, maximalIdeal B,
        ⟨fun h => hnf (isField_iff_maximalIdeal_eq.mpr h), inferInstance⟩, fun p hp => ?_⟩
      have := hp.2
      by_contra hne
      have hlt : p < maximalIdeal B := lt_of_le_of_ne (le_maximalIdeal_of_isPrime p) hne
      have h1 := (Ideal.height_strict_mono_of_isPrime hlt).trans_le hht
      rw [Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot] at h1
      exact hp.1 h1
    exact ((IsDiscreteValuationRing.TFAE B hnf).out 4 1).mp h4
  -- the valuation subring `W ≅ B` of `F`
  let W := SpecialFibreStalk.valuationSubringOfFractionRing B F
  let eB := SpecialFibreStalk.valuationSubringOfFractionRingEquiv B F
  let φ : Spec (.of W) ⟶ Y := Spec.map (CommRingCat.ofHom eB.toRingHom) ≫ Y.fromSpecStalk ξ
  have : IsLocalHom eB.toRingHom := ⟨fun a ha => (isLocalHom_equiv eB).map_nonunit a ha⟩
  have hc : (Spec.map (CommRingCat.ofHom eB.toRingHom)).base (closedPoint W) = closedPoint B :=
    IsLocalRing.comap_closedPoint _
  have hla : IsLocalHom a.hom := by
    refine ((local_hom_TFAE _).out 1 5).mpr ?_
    have h := hbase (closedPoint B)
    rw [show (Y.fromSpecStalk ξ).base (closedPoint B) = ξ from Scheme.fromSpecStalk_closedPoint,
      hξ] at h
    exact (congrArg PrimeSpectrum.asIdeal h).symm
  refine ⟨W, φ, ?_, ?_, ?_, ?_⟩
  · exact (OAI.NumberTheory.Transcendence.RZ.local_iff (algebraMap K F)
      (eB.toRingHom.comp a.hom) hOF).mp inferInstance
  · rw [← hρ, ← Category.assoc, ← Spec.map_comp]
    rfl
  · change (Y.fromSpecStalk ξ).base ((Spec.map (CommRingCat.ofHom eB.toRingHom)).base
      (closedPoint W)) = ξ
    rw [hc, Scheme.fromSpecStalk_closedPoint]
  · have : IsIso (CommRingCat.ofHom eB.toRingHom) :=
      inferInstanceAs (IsIso eB.toCommRingCatIso.hom)
    have : ∀ z, z = closedPoint B → IsIso ((Y.fromSpecStalk ξ).stalkMap z) := by
      rintro z rfl
      exact SpecialFibreStalk.isIso_stalkMap_fromSpecStalk Y ξ
    have h₁ := this _ hc
    let w : Spec (.of W) := closedPoint W
    have h := Scheme.Hom.stalkMap_comp (Spec.map (CommRingCat.ofHom eB.toRingHom))
      (Y.fromSpecStalk ξ) w
    change IsIso (Scheme.Hom.stalkMap
      (Spec.map (CommRingCat.ofHom eB.toRingHom) ≫ Y.fromSpecStalk ξ) w)
    have h₂ : IsIso ((Spec.map (CommRingCat.ofHom eB.toRingHom)).stalkMap w) := inferInstance
    rw [h]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- `isFunctionField_residueField_of_isLocalization` for schemes: let `Y` be an integral scheme
locally of finite type over a discrete valuation ring `R` with fraction field `K`, and `B` a
valuation ring over `R`, with `R → B` local, whose fraction field `F` has transcendence degree `1`
over `K`. If `φ : Spec B → Y` is a morphism over `R` that induces an isomorphism of stalks at the
closed point, then the residue field of `B` is a function field of one variable over that of
`R`. -/
theorem isFunctionField_residueField_of_isIso_stalkMap {R K B F : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing B]
    [IsDomain B] [ValuationRing B] [Algebra R B] [IsLocalHom (algebraMap R B)] [Field F]
    [Algebra B F] [IsFractionRing B F] [Algebra K F] [Algebra R F] [IsScalarTower R K F]
    [IsScalarTower R B F] {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ Spec (.of R))
    [LocallyOfFiniteType π] (φ : Spec (.of B) ⟶ Y) [IsIso (φ.stalkMap (closedPoint B))]
    (hφ : φ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R B))) (hF : Algebra.trdeg K F = 1) :
    IsFunctionField (ResidueField R) (ResidueField B) := by
  let ξ := φ (closedPoint B)
  -- an affine chart `Spec S` at `ξ`
  obtain ⟨U, hU, hξU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top ξ)
  let S := Γ(Y, U)
  have : Nonempty U := ⟨⟨ξ, hξU⟩⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (hU.fromSpec ≫ π)
  let : Algebra R S := a.hom.toAlgebra
  have : Algebra.FiniteType R S := by
    have h : LocallyOfFiniteType (Spec.map a) := ha ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  -- `B` is the localization of `S` at the prime `q` of `ξ`
  let q := hU.primeIdealOf ⟨ξ, hξU⟩
  let b := Y.presheaf.germ U ξ hξU
  have : IsIso (Scheme.stalkClosedPointTo φ) := by
    unfold Scheme.stalkClosedPointTo
    infer_instance
  let e := (asIso (Scheme.stalkClosedPointTo φ)).commRingCatIsoToRingEquiv
  let : Algebra S B := (b ≫ Scheme.stalkClosedPointTo φ).hom.toAlgebra
  have : IsLocalization.AtPrime B q.asIdeal := by
    let : Algebra S (Y.presheaf.stalk ξ) := b.hom.toAlgebra
    have : IsLocalization.AtPrime (Y.presheaf.stalk ξ) q.asIdeal :=
      hU.isLocalization_stalk ⟨ξ, hξU⟩
    exact IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)
  have : IsScalarTower R S B := .of_algebraMap_eq' <| by
    have h : a ≫ b ≫ Scheme.stalkClosedPointTo φ = CommRingCat.ofHom (algebraMap R B) := by
      apply Spec.map_injective
      have h1 : Spec.map b ≫ hU.fromSpec = Y.fromSpecStalk ξ :=
        hU.fromSpecStalk_eq_fromSpecStalk hξU
      rw [Spec.map_comp, Spec.map_comp, ha, ← hφ, Category.assoc, reassoc_of% h1,
        Scheme.Spec_stalkClosedPointTo_fromSpecStalk_assoc]
    exact (congrArg CommRingCat.Hom.hom h).symm
  exact isFunctionField_residueField_of_isLocalization (K := K) (F := F) q.asIdeal hF

end Scheme

end SectionConjecture.NormalModelStalk
