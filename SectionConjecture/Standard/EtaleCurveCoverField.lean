import SectionConjecture.PartI.FreeEtale
import SectionConjecture.Standard.ConstantExtensionPlaces
import SectionConjecture.Standard.EtaleCurveCover
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Etale.Pi

/-!
# Étale covers of a curve: products, and descent along an extension of the constants

* `IsEtaleCurveCover.pi`: a finite product of étale covers is an étale cover.
* `isEtaleCurveCover_of_baseChange`: a finite extension of the function field `M` of a curve over
  `K` is étale over the curve if it embeds in an étale cover of the curve over a larger
  algebraically closed field `C`, since a uniformizer of `M` stays one in the constant extension.
-/

namespace SectionConjecture.Standard

open IsLocalRing IsDedekindDomain

/-- For an unramified algebra over a local ring, an element that vanishes at a point above the
closed point lies in the ideal generated there by the maximal ideal of the base. -/
theorem mem_map_maximalIdeal_of_formallyUnramified {R S W : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [CommRing W] [IsLocalRing W] [Algebra R W] [IsLocalHom (algebraMap R W)] (f : S →ₐ[R] W)
    {b : S} (hb : f b ∈ maximalIdeal W) : f b ∈ (maximalIdeal R).map (algebraMap R W) := by
  let q : Ideal S := (maximalIdeal W).comap f
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have h0 : (maximalIdeal W).comap (algebraMap R W) = maximalIdeal R :=
    ((local_hom_TFAE (algebraMap R W)).out 1 5).mp ‹_›
  have : q.LiesOver (maximalIdeal R) := ⟨by
    rw [← h0, ← f.comp_algebraMap]
    rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver (maximalIdeal R) q
  have h1 := ((Algebra.isUnramifiedAt_iff_map_eq R (maximalIdeal R) q).mp inferInstance).2
  let g : Localization.AtPrime q →+* W := IsLocalization.lift (M := q.primeCompl) (g := f.toRingHom)
    fun s ↦ by
      by_contra h
      exact s.2 ((mem_maximalIdeal _).mpr h)
  have hg (s : S) : g (algebraMap S _ s) = f s := IsLocalization.lift_eq _ s
  have h2 : algebraMap S (Localization.AtPrime q) b ∈ maximalIdeal (Localization.AtPrime q) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hb
  rw [← h1] at h2
  have h3 := Ideal.mem_map_of_mem g h2
  rw [Ideal.map_map, hg] at h3
  convert h3 using 2
  refine RingHom.ext fun r ↦ ?_
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R S (Localization.AtPrime q), hg,
    f.commutes]

/-- The normalization of a discrete valuation ring with residue field of characteristic zero is
étale if a uniformizer generates the maximal ideal at each point. -/
theorem etale_integralClosure_of_uniformizer {K M N : Type} [Field K] [CharZero K] [Field M]
    [Field N] [CharZero M] [Algebra M N] [FiniteDimensional M N] (O : ValuationSubring M)
    [IsDiscreteValuationRing O] (i : K →+* O) {π : O} (hπ : π ∈ maximalIdeal O)
    (h : ∀ Q : Ideal (integralClosure O N), Q.IsMaximal → Q ≠ ⊥ → ∀ a ∈ Q,
      ∃ r, ∃ s ∉ Q, a * s = algebraMap O (integralClosure O N) π * r) :
    Algebra.Etale O (integralClosure O N) := by
  let S := integralClosure O N
  have : IsDedekindDomain S := integralClosure.isDedekindDomain O M N
  have : Module.Finite O S := IsIntegralClosure.finite O M N S
  have hinj : Function.Injective (algebraMap O S) := fun a b hab ↦
    Subtype.ext ((algebraMap M N).injective (congrArg Subtype.val hab))
  have : Module.IsTorsionFree O S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Algebra.FinitePresentation O S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : CharZero O := charZero_of_injective_ringHom i.injective
  change Algebra.Etale O S
  suffices Algebra.FormallyUnramified O S from Algebra.Etale.of_formallyUnramified_of_flat
  refine Algebra.formallyUnramified_iff_forall.mpr fun ⟨Q, hQ⟩ ↦ ?_
  let : Q.IsPrime := hQ
  by_cases hQ0 : Q = ⊥
  · subst hQ0
    exact Algebra.isUnramifiedAt_bot
  have hQm : Q.IsMaximal := hQ.isMaximal hQ0
  have hQO : maximalIdeal O = Q.under O :=
    (eq_maximalIdeal (Ideal.IsMaximal.under O Q)).symm
  have : Q.LiesOver (maximalIdeal O) := ⟨hQO⟩
  let := Localization.AtPrime.algebraOfLiesOver (maximalIdeal O) Q
  refine (Algebra.isUnramifiedAt_iff_map_eq O (maximalIdeal O) Q).mpr ⟨?_, ?_⟩
  · have : CharZero (maximalIdeal O).ResidueField := charZero_of_injective_ringHom
      ((algebraMap O (maximalIdeal O).ResidueField).comp i).injective
    infer_instance
  · rw [← Localization.AtPrime.map_eq_maximalIdeal,
      IsScalarTower.algebraMap_eq O S (Localization.AtPrime Q), ← Ideal.map_map]
    refine le_antisymm (Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr hQO.le)) ?_
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨r, s, hs, he⟩ := h Q hQm hQ0 a ha
    have hu : IsUnit (algebraMap S (Localization.AtPrime Q) s) :=
      IsLocalization.map_units _ (⟨s, hs⟩ : Q.primeCompl)
    rw [Ideal.mem_comap, ← Ideal.mul_unit_mem_iff_mem _ hu, ← map_mul, he]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hπ))

section Pi

variable {K M : Type} [Field K] [Field M] [Algebra K M] {ι : Type} [Finite ι] {N : ι → Type}
  [∀ i, CommRing (N i)] [∀ i, Algebra M (N i)]

/-- A family is integral if its members are. -/
theorem isIntegral_pi {O : Type} [CommRing O] [∀ i, Algebra O (N i)] {x : ∀ i, N i}
    (hx : ∀ i, IsIntegral O (x i)) : IsIntegral O x := by
  classical
  have := Fintype.ofFinite ι
  choose p hp hpx using hx
  refine ⟨∏ i, p i, Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hp i, funext fun i ↦ ?_⟩
  change Pi.evalRingHom N i (Polynomial.eval₂ _ _ _) = 0
  rw [Polynomial.hom_eval₂]
  change Polynomial.eval₂ (algebraMap O (N i)) (x i) _ = 0
  rw [Polynomial.eval₂_finsetProd]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hpx i)

/-- A finite product of étale covers of a curve is an étale cover. -/
theorem IsEtaleCurveCover.pi (h : ∀ i, IsEtaleCurveCover K M (N i)) :
    IsEtaleCurveCover K M (∀ i, N i) := by
  have h1 : ∀ i, Module.Finite M (N i) := fun i ↦ (h i).finite
  have h2 : ∀ i, Algebra.Etale M (N i) := fun i ↦ (h i).etale
  refine ⟨inferInstance, inferInstance, fun O hO ↦ ?_⟩
  have h3 : ∀ i, Algebra.Etale O (integralClosure O (N i)) := fun i ↦
    (h i).etale_integralClosure O hO
  let f : integralClosure O (∀ i, N i) →ₐ[O] ∀ i, integralClosure O (N i) :=
    AlgHom.pi fun i ↦ (((Pi.evalAlgHom O N i).comp (integralClosure O (∀ i, N i)).val).codRestrict
      (integralClosure O (N i)) fun x ↦ x.2.map (Pi.evalAlgHom O N i))
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ Subtype.ext (funext fun i ↦ ?_), fun y ↦ ?_⟩
    · exact congrArg Subtype.val (congrFun h i)
    · exact ⟨⟨fun i ↦ (y i : N i), isIntegral_pi fun i ↦ (y i).2⟩, rfl⟩
  exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective f hf).symm

end Pi

section Descent

variable {K C M M' T N' : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field C] [Algebra K C]
  [Field M] [Algebra K M] [Field M'] [Algebra C M'] [Algebra M M'] [Field T] [IsAlgClosed T]
  [Algebra M' T] [Algebra C T] [IsScalarTower C M' T] [Algebra M T] [IsScalarTower M M' T]
  [Algebra K T] [IsScalarTower K M T] [IsScalarTower K C T] [CommRing N'] [Algebra M' N']

omit [IsAlgClosed K] [CharZero K] [Algebra K C] [Algebra K M] [IsAlgClosed T] [Algebra K T]
  [IsScalarTower K M T] [IsScalarTower K C T] in
/-- If `M` generates `M'` over `C`, then it generates the image of `M'` in `T`. -/
theorem algebraMap_mem_adjoin
    (hgen : IntermediateField.adjoin C (Set.range (algebraMap M M')) = ⊤) (x : M') :
    algebraMap M' T x ∈ IntermediateField.adjoin C (Set.range (algebraMap M T)) := by
  have h : x ∈ IntermediateField.adjoin C (Set.range (algebraMap M M')) := hgen ▸ trivial
  have h1 : IsScalarTower.toAlgHom C M' T x ∈
      (IntermediateField.adjoin C (Set.range (algebraMap M M'))).map
        (IsScalarTower.toAlgHom C M' T) := ⟨x, h, rfl⟩
  rw [IntermediateField.adjoin_map, ← Set.range_comp] at h1
  rw [show (algebraMap M T : M → T) = IsScalarTower.toAlgHom C M' T ∘ algebraMap M M' from
    funext fun m ↦ IsScalarTower.algebraMap_apply M M' T m]
  exact h1

/-- **Étaleness descends along an extension of the constants.** Let `N ⊆ T` be a finite extension
of `M` in the image of an étale cover `N'` of the curve over `C`, such that the elements of `N`
that are integral over a valuation ring of `M'` lift to integral elements of `N'`. Then `N` is an
étale cover of the curve over `K`. -/
theorem isEtaleCurveCover_of_baseChange (hM : IsCurveFunctionField K M)
    (hM' : IsCurveFunctionField C M')
    (hgen : IntermediateField.adjoin C (Set.range (algebraMap M M')) = ⊤)
    (hN' : IsEtaleCurveCover C M' N') (j : N' →ₐ[M'] T) (N : IntermediateField M T)
    [FiniteDimensional M N] (hlift : ∀ (O : ValuationSubring M') (x : N), IsIntegral O (x : T) →
      ∃ b : N', IsIntegral O b ∧ j b = x) : IsEtaleCurveCover K M N := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have := hM.isFunctionField
  have := hN'.finite
  have : Algebra.FinitePresentation M N := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hNe : Algebra.Etale M N := ⟨Algebra.FormallyEtale.of_isSeparable M N, inferInstance⟩
  refine ⟨inferInstance, hNe, fun O hO ↦ ?_⟩
  by_cases hOt : O = ⊤
  · subst hOt
    let O : ValuationSubring M := ⊤
    let e : O ≃ₐ[O] M :=
      AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, trivial⟩, rfl⟩⟩
    have : Algebra.Etale O M := Algebra.Etale.of_equiv e
    have h1 : Algebra.Etale O N := Algebra.Etale.comp _ M N
    let e' : integralClosure O N ≃ₐ[O] N :=
      AlgEquiv.ofBijective (integralClosure O N).val
        ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, (Algebra.IsIntegral.isIntegral (R := M)
          x).map_of_comp_eq e.symm.toRingHom (RingHom.id N)
            (RingHom.ext fun y ↦ congrArg (algebraMap M N) (e.apply_symm_apply y))⟩, rfl⟩⟩
    exact Algebra.Etale.of_equiv e'.symm
  let P : WeilCurves.FunctionField.Place K M := ⟨O, hOt, hO⟩
  have : IsDiscreteValuationRing O := WeilCurves.FunctionField.Place.isDiscreteValuationRing P
  obtain ⟨π, hπ⟩ := P.exists_ord_eq_one
  obtain ⟨hπ0, hπn⟩ := P.ord_pos_iff.mp (hπ ▸ one_pos)
  obtain ⟨hπO, hπm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hπn
  refine etale_integralClosure_of_uniformizer O ((algebraMap K M).codRestrict O.toSubring hO) hπm
    fun Q hQ hQ0 a ha ↦ ?_
  let S := integralClosure O N
  have : IsDedekindDomain S := integralClosure.isDedekindDomain O M N
  have : IsFractionRing S N := integralClosure.isFractionRing_of_finite_extension M N
  let v : HeightOneSpectrum S := ⟨Q, hQ.isPrime, hQ0⟩
  let O₁ := HeightOneSpectrum.valuationSubringAtPrime N v
  have hSO (s : S) : (s : N) ∈ O₁ :=
    WeilCurves.FunctionField.algebraMap_mem_valuationSubringAtPrime v s
  have hOO (x : O) : algebraMap M N x ∈ O₁ := hSO (algebraMap O S x)
  have hQn (s : S) : s ∈ Q ↔ (s : N) ∈ O₁.nonunits := by
    have h1 := WeilCurves.FunctionField.mem_heightOneBelow (O := O₁)
      (hO := WeilCurves.FunctionField.valuationSubringAtPrime_ne_top v) (hR := hSO) (r := s)
    rwa [WeilCurves.FunctionField.heightOneBelow_valuationSubringAtPrime v] at h1
  have hπQ : algebraMap O S ⟨π, hπO⟩ ∈ Q := by
    have h1 : (⟨π, hπO⟩ : O) ∈ Q.under O :=
      (eq_maximalIdeal (Ideal.IsMaximal.under O Q)).symm ▸ hπm
    exact h1
  have : IsScalarTower K N T := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K M T, IsScalarTower.algebraMap_apply M N T,
      ← IsScalarTower.algebraMap_apply K M N]
  -- Extend the valuation ring of `N` at `Q` to one containing the new constants.
  obtain ⟨W, hWC, hW⟩ := exists_valuationSubring_extension (N := N)
    (linearDisjoint_algebraicClosure_constants (T := T) hM hM' hgen)
    (fun x ↦ mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R := M) x).algebraMap)) O₁
    fun c ↦ IsScalarTower.algebraMap_apply K M N c ▸ hOO ⟨algebraMap K M c, hO c⟩
  have hWP (x : M) : algebraMap M T x ∈ W ↔ x ∈ P.1 := by
    let U : ValuationSubring M := W.comap (algebraMap M T)
    have hle : P.1 ≤ U := fun x hx ↦ by
      change algebraMap N T (algebraMap M N x) ∈ W
      exact (hW _).mpr (hOO ⟨x, hx⟩)
    have hne : U ≠ ⊤ := fun h ↦ by
      have h1 : π⁻¹ ∈ U := h ▸ trivial
      have h2 : algebraMap M N π⁻¹ ∈ O₁ := (hW _).mp h1
      rw [map_inv₀] at h2
      have h3 := (hQn _).mp hπQ
      rw [ValuationSubring.mem_nonunits_iff_or] at h3
      exact h3.elim ((map_ne_zero (algebraMap M N)).mpr hπ0) fun h ↦ h h2
    rw [ValuationSubring.eq_of_le_of_ne_top _ hle hne]
    rfl
  let O' : ValuationSubring M' := W.comap (algebraMap M' T)
  have : Algebra.Etale O' (integralClosure O' N') := hN'.etale_integralClosure O' fun c ↦ by
    change algebraMap M' T (algebraMap C M' c) ∈ W
    rw [← IsScalarTower.algebraMap_apply C M' T]
    exact hWC c
  let i : O' →+* W := ((algebraMap M' T).comp O'.subtype).codRestrict W.toSubring fun x ↦ x.2
  let : Algebra O' W := i.toAlgebra
  have : IsLocalHom (algebraMap O' W) := ⟨fun x hx ↦ by
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    have hy : algebraMap M' T x * (y : T) = 1 := congrArg Subtype.val hy
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : M')⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ ?_)⟩
    · change algebraMap M' T (x : M')⁻¹ ∈ W
      rw [map_inv₀, inv_eq_of_mul_eq_one_right hy]
      exact y.2
    · rintro h
      rw [h, map_zero, zero_mul] at hy
      exact zero_ne_one hy⟩
  have hint (b : integralClosure O' N') : j b ∈ W := by
    have h2 : IsIntegral W (j b) := b.2.map_of_comp_eq i j.toRingHom (RingHom.ext fun x ↦
      (j.commutes (x : M')).symm)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
    exact hy ▸ y.2
  let f : integralClosure O' N' →ₐ[O'] W :=
    { (j.toRingHom.comp (algebraMap (integralClosure O' N') N')).codRestrict W.toSubring hint with
      commutes' := fun x ↦ Subtype.ext (j.commutes (x : M')) }
  -- Lift `a` to `N'`; it lies in the ideal generated by a uniformizer of `M`.
  have haO' : IsIntegral O' ((a : N) : T) := by
    let i' : O →+* O' := ((algebraMap M M').comp O.subtype).codRestrict O'.toSubring fun x ↦ by
      change algebraMap M' T (algebraMap M M' x) ∈ W
      rw [← IsScalarTower.algebraMap_apply M M' T]
      exact (hWP x).mpr x.2
    exact IsIntegral.map_of_comp_eq i' (algebraMap N T)
      (RingHom.ext fun x ↦ (IsScalarTower.algebraMap_apply M M' T x).symm) a.2
  obtain ⟨b, hb, hba⟩ := hlift O' a haO'
  have haW : ((a : N) : T) ∈ W.nonunits := by
    have h1 := (hQn a).mp ha
    rw [ValuationSubring.mem_nonunits_iff_or] at h1 ⊢
    refine h1.imp (fun h ↦ by rw [h]; rfl) fun h h' ↦ h ((hW _).mp ?_)
    rw [map_inv₀]
    exact h'
  have hfb : f ⟨b, hb⟩ ∈ maximalIdeal W := by
    obtain ⟨h1, h2⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp haW
    rw [show f ⟨b, hb⟩ = ⟨_, h1⟩ from Subtype.ext hba]
    exact h2
  have hdiv (w : W) (hw : w ∈ (maximalIdeal O').map (algebraMap O' W)) :
      (w : T) / algebraMap M T π ∈ W := by
    induction hw using Submodule.span_induction with
    | zero => rw [ZeroMemClass.coe_zero, zero_div]; exact W.zero_mem
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      refine div_uniformizer_mem P W hWC hWP hπ (y := algebraMap M' T x) ?_ ?_
      · exact algebraMap_mem_adjoin hgen x
      · have h0 : maximalIdeal O' ≤ (maximalIdeal W).comap (algebraMap O' W) :=
          ((local_hom_TFAE (algebraMap O' W)).out 1 4).mp ‹_›
        have h1 : algebraMap O' W x ∈ maximalIdeal W := h0 hx
        exact ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mpr ⟨_, h1⟩
    | add x y _ _ hx hy => rw [W.coe_add, add_div]; exact W.add_mem _ _ hx hy
    | smul c x _ hx => rw [smul_eq_mul, W.coe_mul, mul_div_assoc]; exact W.mul_mem _ _ c.2 hx
  have h1 := hdiv _ (mem_map_maximalIdeal_of_formallyUnramified f hfb)
  have h2 : (a : N) / algebraMap M N π ∈ O₁ := by
    rw [← hW, map_div₀, ← IsScalarTower.algebraMap_apply M N T]
    change j b / _ ∈ W at h1
    rwa [hba] at h1
  obtain ⟨r, s, hs, he⟩ := h2
  have hs0 : algebraMap S N s ≠ 0 := fun h ↦ hs (by
    rw [(map_eq_zero_iff _ (IsFractionRing.injective S N)).mp h]
    exact Q.zero_mem)
  refine ⟨r, s, hs, IsFractionRing.injective S N ?_⟩
  rw [map_mul, map_mul]
  change (a : N) * algebraMap S N s = algebraMap M N π * algebraMap S N r
  have hπN : algebraMap M N π ≠ 0 := (map_ne_zero _).mpr hπ0
  rw [div_eq_iff hπN] at he
  rw [he, mul_right_comm, inv_mul_cancel_right₀ hs0, mul_comm]

end Descent

end SectionConjecture.Standard
