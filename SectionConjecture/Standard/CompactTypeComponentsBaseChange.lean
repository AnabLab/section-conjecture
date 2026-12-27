import SectionConjecture.Foundations.CompositumValuation
import SectionConjecture.Standard.NormalModelBaseChangeGeneric

/-!
# The components of the base change of a normal model

This file proves S4 of step 5 of #2313 (`NormalModel.components_baseChange` in
`Standard/CompactTypeAction.lean`) for a normal model `𝒳'` of `X_L` over `O'` with a flat morphism
`p : 𝒳' → 𝒳` over `Spec O' → Spec O` that is compatible with the generic points
(`NormalModel.components_of_flat`).

* `p` maps component points to component points (`NormalModel.isComponentPoint_map`), and every
  component point in its image is the image of one (`NormalModel.exists_isComponentPoint_map_eq`).
* The valuation of `ζ'` restricts to that of `p ζ'` (`NormalModel.IsComponentValuation.comap_eq`).
* As the valuation `v` of `p ζ'` has ramification index `1` and `O'` has the residue field of `O`,
  there is only one valuation ring `u` of `F_L` over `v` and `O'`. It has ramification index `1`
  over `O'` and the residue field of `v` (`exists_isAdapted`, `CompositumValuation.IsAdapted`).
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GoodModel (comapRingHom)

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F] {L : Type} [Field L] [Algebra K L]
  {O' : ValuationSubring L} {X' : SmoothProjCurve L} {FL : Type} [Field FL] [Algebra L FL]
  [Algebra F FL]

/-! ### Component points -/

/-- For discrete valuation rings `O ⊆ O'`, only the closed point of `Spec O'` lies over the closed
point of `Spec O`. -/
theorem specMap_comapRingHom_eq_closedPoint_iff [IsDiscreteValuationRing O]
    [IsDiscreteValuationRing O'] (hO' : O'.comap (algebraMap K L) = O) (z : Spec (.of O')) :
    (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))).base z = closedPoint O ↔
      z = closedPoint O' := by
  have hloc : IsLocalHom (comapRingHom (algebraMap K L) hO') :=
    FundamentalInequality.isLocalHom_toMap hO'
  constructor
  · intro h
    have hz : z.asIdeal ≠ ⊥ := by
      intro h0
      have h1 : z.asIdeal.comap (comapRingHom (algebraMap K L) hO') = maximalIdeal O :=
        congrArg PrimeSpectrum.asIdeal h
      rw [h0] at h1
      refine IsDiscreteValuationRing.not_a_field O (h1 ▸ ?_)
      refine (RingHom.injective_iff_ker_eq_bot _).mp fun a b hab ↦ ?_
      exact Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val hab))
    exact PrimeSpectrum.ext (eq_maximalIdeal (z.2.isMaximal hz))
  · rintro rfl
    exact IsLocalRing.comap_closedPoint (comapRingHom (algebraMap K L) hO')

/-- `Spec O' → Spec O` is flat for a discrete valuation ring `O`, as `O'` is torsion-free. -/
theorem flat_specMap_comapRingHom [IsDiscreteValuationRing O]
    (hO' : O'.comap (algebraMap K L) = O) :
    Flat (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))) := by
  let : Algebra O O' := (comapRingHom (algebraMap K L) hO').toAlgebra
  have : Module.IsTorsionFree O O' :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b hab ↦
      Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val hab))
  exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

namespace NormalModel

section Points

variable [IsDiscreteValuationRing O] [IsDiscreteValuationRing O'] {𝒳 : X.NormalModel O}
  {𝒳' : X'.NormalModel O'} (hO' : O'.comap (algebraMap K L) = O) (p : 𝒳'.sch.left ⟶ 𝒳.sch.left)
  (hp : p ≫ 𝒳.sch.hom =
    𝒳'.sch.hom ≫ Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')))

include hp in
/-- A point of `𝒳'` lies in the special fibre exactly when its image in `𝒳` does. -/
theorem hom_base_eq_closedPoint_iff (x : 𝒳'.sch.left) :
    𝒳.sch.hom.base (p.base x) = closedPoint O ↔ 𝒳'.sch.hom.base x = closedPoint O' := by
  rw [← specMap_comapRingHom_eq_closedPoint_iff hO']
  exact iff_of_eq (congrArg (· = closedPoint O) (congrArg (fun f ↦ f.base x) hp))

include hp in
/-- **A flat morphism `𝒳' → 𝒳` over `O → O'` maps component points to component points**, as
generizations lift along flat morphisms. -/
theorem isComponentPoint_map [Flat p] {ζ : 𝒳'.sch.left} (hζ : 𝒳'.IsComponentPoint ζ) :
    𝒳.IsComponentPoint (p.base ζ) := by
  refine ⟨(hom_base_eq_closedPoint_iff hO' p hp ζ).mpr hζ.1, fun y hy hyζ ↦ ?_⟩
  obtain ⟨y', hy', rfl⟩ := Flat.generalizingMap p hyζ
  rw [hζ.2 y' ((hom_base_eq_closedPoint_iff hO' p hp y').mp hy) hy']

include hp in
/-- Every component point of `𝒳` in the image of `𝒳'` is the image of a component point. -/
theorem exists_isComponentPoint_map_eq {ζ : 𝒳.sch.left} (hζ : 𝒳.IsComponentPoint ζ)
    (hs : ζ ∈ Set.range p.base) : ∃ ζ', 𝒳'.IsComponentPoint ζ' ∧ p.base ζ' = ζ := by
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨ζ', hζ', hx⟩ := 𝒳'.exists_isComponentPoint_specializes x
    ((hom_base_eq_closedPoint_iff hO' p hp x).mp hζ.1)
  exact ⟨ζ', hζ', hζ.2 _ ((hom_base_eq_closedPoint_iff hO' p hp ζ').mpr hζ'.1)
    (hx.map p.continuous)⟩

end Points

omit [Algebra K L] in
/-- **The valuations of the components restrict to each other.** Let `p : 𝒳' → 𝒳` be compatible with
the generic points. If `u` is the valuation of `ζ'` and `v` that of `p ζ'`, then `u ∩ F = v`: both
contain the local ring of `𝒳` at `p ζ'`, which is `v`, and `u` dominates it. -/
theorem IsComponentValuation.comap_eq {𝒳 : X.NormalModel O} {𝒳' : X'.NormalModel O'}
    (p : 𝒳'.sch.left ⟶ 𝒳.sch.left) {ηX : SAV.spec K F ⟶ X.toOver} {ηL : SAV.spec L FL ⟶ X'.toOver}
    (hgen : 𝒳'.genericPoint ηL ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap F FL)) ≫ 𝒳.genericPoint ηX)
    {u : ValuationSubring FL} {v : ValuationSubring F} {ζ : 𝒳'.sch.left}
    (hu : 𝒳'.IsComponentValuation ηL u ζ) (hv : 𝒳.IsComponentValuation ηX v (p.base ζ)) :
    u.comap (algebraMap F FL) = v := by
  obtain ⟨-, l, hl, hlζ, -⟩ := hu
  obtain ⟨-, φ, hφ, hφξ, hφi⟩ := hv
  have h : (l ≫ p) (closedPoint u) = φ (closedPoint v) :=
    (congrArg p.base hlζ).trans hφξ.symm
  let b := Scheme.stalkTo (l ≫ p) (specializes_of_eq h)
  have hb : IsLocalHom b.hom := Scheme.isLocalHom_stalkTo (l ≫ p) h
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap u FL)) ≫ l ≫ p =
      Spec.map (CommRingCat.ofHom ((algebraMap F FL).comp (algebraMap v F))) ≫ φ := by
    rw [reassoc_of% hl, hgen, ← hφ, ← Category.assoc, ← Spec.map_comp]
    rfl
  have key (g : v) : ∃ t, (Scheme.stalkClosedPointTo φ).hom t = g ∧
      ((b.hom t : u) : FL) = algebraMap F FL g := by
    obtain ⟨t, rfl⟩ := (bijective_stalkClosedPointTo 𝒳 φ hφi).2 g
    have e := Scheme.stalkTo_comp_eq_of_comp_eq hcomp (specializes_of_eq h) specializes_rfl
    rw [Scheme.stalkTo_rfl] at e
    exact ⟨t, rfl, congrArg (fun g => g.hom t) e⟩
  ext x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hxv
    have hx' : x⁻¹ ∈ v := (v.mem_or_inv_mem x).resolve_left hxv
    have hx0 : x ≠ 0 := by rintro rfl; exact hxv (zero_mem _)
    obtain ⟨t, ht, htb⟩ := key ⟨x⁻¹, hx'⟩
    have hbu : IsUnit (b.hom t) := by
      refine IsUnit.of_mul_eq_one ⟨algebraMap F FL x, hx⟩ (Subtype.ext ?_)
      change ((b.hom t : u) : FL) * algebraMap F FL x = 1
      rw [htb, ← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hvu : IsUnit (⟨x⁻¹, hx'⟩ : v) := ht ▸ (isUnit_of_map_unit b.hom t hbu).map _
    obtain ⟨⟨y, hy⟩, hxy⟩ := hvu.exists_right_inv
    have : x⁻¹ * y = 1 := congrArg Subtype.val hxy
    exact hxv ((inv_mul_eq_one₀ hx0).mp this ▸ hy)
  · obtain ⟨t, -, ht⟩ := key ⟨x, hx⟩
    exact ht ▸ (b.hom t).2

end NormalModel

/-! ### The valuations over `v` and `O'` -/

section Valuations

variable {v : ValuationSubring F}

/-- A valuation ring `v` of `F` over a discrete valuation ring `O` with ramification index `1` is a
discrete valuation ring, with the uniformizer of `O`. -/
theorem isDiscreteValuationRing_of_ramification_eq_one [IsDiscreteValuationRing O]
    (hv : v.comap (algebraMap K F) = O)
    (he : ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c)) :
    IsDiscreteValuationRing v := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let f := FundamentalInequality.toMap hv
  have hf : IsLocalHom f := FundamentalInequality.isLocalHom_toMap hv
  have key (x : v) (hx : x ≠ 0) : ∃ n : ℕ, Associated (f ϖ ^ n) x := by
    have hx' : (x : F) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    obtain ⟨c, hc⟩ := he x hx'
    have hcO : c ∈ O := (SetLike.ext_iff.mp hv c).mp
      ((v.valuation_le_one_iff _).mp (hc ▸ (v.valuation_le_one_iff _).mpr x.2))
    have hc0 : (⟨c, hcO⟩ : O) ≠ 0 := by
      intro h
      have h : c = 0 := congrArg Subtype.val h
      rw [h, map_zero, map_zero, map_eq_zero] at hc
      exact hx' hc
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc0 hϖ
    refine ⟨n, (map_pow f ϖ n ▸ hn.symm.map f).trans ?_⟩
    have hd (a b : v) (hab : v.valuation a = v.valuation b) (hb : (b : F) ≠ 0) : a ∣ b := by
      have ha : (a : F) ≠ 0 := by
        intro h
        rw [h, map_zero, eq_comm, map_eq_zero] at hab
        exact hb hab
      refine ⟨⟨b / a, ?_⟩, Subtype.ext (mul_div_cancel₀ (b : F) ha).symm⟩
      rw [← v.valuation_le_one_iff, map_div₀, hab, div_self ((Valuation.ne_zero_iff _).mpr hb)]
    refine associated_of_dvd_dvd (hd _ _ hc.symm hx') (hd _ _ hc fun h ↦ hc0 (Subtype.ext ?_))
    exact (map_eq_zero (algebraMap K F)).mp h
  have hu : ¬ IsUnit (f ϖ) := fun h ↦ hϖ.not_isUnit (isUnit_of_map_unit f ϖ h)
  have h0 : f ϖ ≠ 0 := fun h ↦ hϖ.ne_zero
    (Subtype.ext ((map_eq_zero (algebraMap K F)).mp (congrArg Subtype.val h)))
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨f ϖ, ⟨hu, fun a b hab ↦ ?_⟩, fun {x} hx ↦ key x hx⟩
  obtain ⟨n, hn⟩ := key a fun h ↦ h0 (by rw [hab, h, zero_mul])
  obtain ⟨m, hm⟩ := key b fun h ↦ h0 (by rw [hab, h, mul_zero])
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact .inl (associated_one_iff_isUnit.mp (by simpa using hn.symm))
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact .inr (associated_one_iff_isUnit.mp (by simpa using hm.symm))
  have h2 : f ϖ * f ϖ ∣ f ϖ * 1 := by
    conv_rhs => rw [mul_one, hab]
    exact mul_dvd_mul ((dvd_pow_self _ hn0.ne').trans hn.dvd)
      ((dvd_pow_self _ hm0.ne').trans hm.dvd)
  exact absurd (isUnit_of_dvd_one ((mul_dvd_mul_iff_left h0).mp h2)) hu

/-- For `O'` a discrete valuation ring over `O` with the same residue field, and `v` a valuation
ring of `F` over `O` with ramification index `1`, the hypotheses of
`CompositumValuation.IsAdapted` hold for a uniformizer of `O'`. -/
theorem exists_isAdapted [IsDiscreteValuationRing O'] (hO' : O'.comap (algebraMap K L) = O)
    (hv : v.comap (algebraMap K F) = O)
    (he : ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c))
    (hres : letI := FundamentalInequality.residueAlgebra hO'
      Function.Surjective (algebraMap (ResidueField O) (ResidueField O')))
    (hcomm : (algebraMap F FL).comp (algebraMap K F) = (algebraMap L FL).comp (algebraMap K L))
    (hgen : IntermediateField.adjoin L (Set.range (algebraMap F FL)) = ⊤) :
    ∃ ϖ, CompositumValuation.IsAdapted (algebraMap F FL) (algebraMap L FL) v O' ϖ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have hmax (c : L) (hc : c ∈ O'.nonunits) : ∃ c' ∈ O', c = ϖ * c' := by
    obtain ⟨hc', hc⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hc
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hc
    obtain ⟨d, hd⟩ := hc
    exact ⟨d, d.2, congrArg Subtype.val hd⟩
  have hK (a : K) : algebraMap F FL (algebraMap K F a) = algebraMap L FL (algebraMap K L a) :=
    RingHom.congr_fun hcomm a
  refine ⟨ϖ, fun h0 ↦ hϖ.ne_zero (Subtype.ext h0), ?_, ?_, fun c hc ↦ ?_, fun a ha ↦ ?_⟩
  · rw [ValuationSubring.coe_mem_nonunits_iff, hϖ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self ϖ
  · rw [Set.union_comm]
    exact congrArg IntermediateField.toSubfield hgen
  · obtain ⟨o, ho⟩ := hres (residue O' ⟨c, hc⟩)
    obtain ⟨o, rfl⟩ := residue_surjective o
    rw [FundamentalInequality.residueAlgebra_algebraMap_residue, ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff] at ho
    obtain ⟨c', hc', h⟩ := hmax _ ho
    refine ⟨algebraMap K F o, (SetLike.ext_iff.mp hv _).mpr o.2, -c', neg_mem hc', ?_⟩
    · have h : algebraMap K L o - c = ϖ * c' := h
      rw [hK, ← map_mul, ← map_add]
      congr 1
      linear_combination -h
  · rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, zero_mem _, by simp⟩
    obtain ⟨c, hc⟩ := he a ha0
    have hc0 : algebraMap K F c ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_eq_zero] at hc
      exact ha0 hc
    have hcv : algebraMap K F c ∈ v.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff, ← hc]
      exact ha
    rw [← FundamentalInequality.mem_nonunits_comap, hv, ← hO',
      FundamentalInequality.mem_nonunits_comap] at hcv
    obtain ⟨c', hc', h⟩ := hmax _ hcv
    have hq : a / algebraMap K F c ∈ v := by
      rw [← v.valuation_le_one_iff, map_div₀, hc, div_self ((Valuation.ne_zero_iff _).mpr hc0)]
    refine ⟨algebraMap L FL c' * algebraMap F FL (a / algebraMap K F c),
      mul_mem (CompositumValuation.right_mem hc') (CompositumValuation.left_mem hq), ?_⟩
    rw [← mul_assoc, ← map_mul, ← h, ← hK, ← map_mul, mul_div_cancel₀ _ hc0]

end Valuations

/-- **The components of a flat base change.** Let `𝒳` be a normal model of `X` over a discrete
valuation ring `O` with algebraically closed residue field, whose components are the centres of
the distinct valuations `v_i`, of ramification index `1`. Let `L / K` be finite, `O'` a discrete
valuation ring of `L` over `O`, and `𝒳'` a normal model over `O'` with a flat morphism `p : 𝒳' → 𝒳`
over `O → O'` that is compatible with the generic points and whose image contains the component
points. Let `u_i` be valuation rings of `F_L = F · L` over `v_i` and `O'`. Then the components of
`𝒳'` are the centres of the `u_i`, which are distinct, have ramification index `1`, and have
function fields of the same genus as those of the `v_i`. -/
theorem NormalModel.components_of_flat [CharZero K] [IsDiscreteValuationRing O]
    [IsDiscreteValuationRing O'] [IsAlgClosed (ResidueField O)] [FiniteDimensional K L]
    (hO' : O'.comap (algebraMap K L) = O) {𝒳 : X.NormalModel O} {𝒳' : X'.NormalModel O'}
    {ηX : SAV.spec K F ⟶ X.toOver} {ηL : SAV.spec L FL ⟶ X'.toOver}
    (hηL : Flat ηL.left ∧ Mono ηL.left) (hF : IsCurveFunctionField K F)
    (hFL : IsCurveFunctionField L FL)
    (hcomm : (algebraMap F FL).comp (algebraMap K F) = (algebraMap L FL).comp (algebraMap K L))
    (hadj : IntermediateField.adjoin L (Set.range (algebraMap F FL)) = ⊤)
    (p : 𝒳'.sch.left ⟶ 𝒳.sch.left) [Flat p]
    (hp : p ≫ 𝒳.sch.hom =
      𝒳'.sch.hom ≫ Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')))
    (hgen : 𝒳'.genericPoint ηL ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap F FL)) ≫ 𝒳.genericPoint ηX)
    (hs : ∀ ζ, 𝒳.IsComponentPoint ζ → ζ ∈ Set.range p.base)
    {V : Type} [Fintype V] {v : V → ValuationSubring F} (hinj : Function.Injective v)
    (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hpos : ∀ i, 0 < (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))))
    (hsum : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))) = TauCeti.genus K F)
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ)
    {u : V → ValuationSubring FL} (huv : ∀ i, (u i).comap (algebraMap F FL) = v i)
    (hu : ∀ i, (u i).comap (algebraMap L FL) = O') :
    Function.Injective u ∧
      (∀ i, ∀ x : FL, x ≠ 0 → ∃ c : L,
        (u i).valuation x = (u i).valuation (algebraMap L FL c)) ∧
      (∀ i, letI := FundamentalInequality.residueAlgebra (hu i)
        TauCeti.IsFunctionField (ResidueField O') (ResidueField (u i))) ∧
      (∀ i, 0 < (letI := FundamentalInequality.residueAlgebra (hu i)
        TauCeti.genus (ResidueField O') (ResidueField (u i)))) ∧
      (∑ i, (letI := FundamentalInequality.residueAlgebra (hu i)
        TauCeti.genus (ResidueField O') (ResidueField (u i))) = TauCeti.genus L FL) ∧
      (∀ i, ∃ ζ, 𝒳'.IsComponentValuation ηL (u i) ζ) ∧
      ∀ ζ, 𝒳'.IsComponentPoint ζ → ∃ i, 𝒳'.IsComponentValuation ηL (u i) ζ := by
  -- the residue field of `O'` is that of `O`
  have hres : letI := FundamentalInequality.residueAlgebra hO'
      Function.Bijective (algebraMap (ResidueField O) (ResidueField O')) := by
    let := FundamentalInequality.residueAlgebra hO'
    have := FundamentalInequality.finiteDimensional hO'
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  have : FiniteDimensional F FL := finiteDimensional_of_adjoin_range_eq_top hcomm hadj
  have hDVR (i : V) : IsDiscreteValuationRing (v i) :=
    isDiscreteValuationRing_of_ramification_eq_one (hv i) (he i)
  have hDVR' (i : V) : IsDiscreteValuationRing (u i) :=
    FundamentalInequality.isDiscreteValuationRing_of_comap_eq (huv i)
  choose ϖ hϖ using fun i ↦ exists_isAdapted (FL := FL) hO' (hv i) (he i) hres.2 hcomm hadj
  -- the valuation of a component point `ζ'` is `u_i`, for `v_i` the valuation of `p ζ'`
  have key (ζ : 𝒳'.sch.left) (hζ : 𝒳'.IsComponentPoint ζ) (i : V)
      (hi : 𝒳.IsComponentValuation ηX (v i) (p.base ζ)) : 𝒳'.IsComponentValuation ηL (u i) ζ := by
    obtain ⟨u', hu', hζ'⟩ := 𝒳'.exists_isComponentValuation ηL hηL ζ hζ
    rwa [(hϖ i).eq_of_comap_eq (huv i) (hu i) (hζ'.comap_eq p hgen hi) hu']
  have hcomp' (i : V) : ∃ ζ, 𝒳'.IsComponentValuation ηL (u i) ζ := by
    obtain ⟨ζ, hζ⟩ := hcomp i
    obtain ⟨ζ', hζ', rfl⟩ := exists_isComponentPoint_map_eq hO' p hp hζ.1 (hs ζ hζ.1)
    exact ⟨ζ', key ζ' hζ' i hζ⟩
  -- the genera agree, as `κ(v_i) → κ(u_i)` is bijective
  have hgenus (i : V) : (letI := FundamentalInequality.residueAlgebra (hv i);
      TauCeti.genus (ResidueField O) (ResidueField (v i))) =
      (letI := FundamentalInequality.residueAlgebra (hu i);
        TauCeti.genus (ResidueField O') (ResidueField (u i))) := by
    let a₁ := FundamentalInequality.residueAlgebra hO'
    let a₂ := FundamentalInequality.residueAlgebra (hv i)
    let a₃ := FundamentalInequality.residueAlgebra (hu i)
    let a₄ := FundamentalInequality.residueAlgebra (huv i)
    have hsurj : Function.Surjective (algebraMap (ResidueField (v i)) (ResidueField (u i))) := by
      intro y
      obtain ⟨x, rfl⟩ := residue_surjective y
      obtain ⟨a, ha, hxa⟩ := (hϖ i).exists_sub_mem_nonunits (huv i) (hu i) x.2
      refine ⟨residue _ ⟨a, ha⟩, ?_⟩
      rw [FundamentalInequality.residueAlgebra_algebraMap_residue, eq_comm, ← sub_eq_zero,
        ← map_sub, residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
      exact hxa
    have hbij : Function.Bijective (algebraMap (ResidueField (v i)) (ResidueField (u i))) :=
      ⟨RingHom.injective _, hsurj⟩
    refine genus_eq_of_semilinearEquiv (RingEquiv.ofBijective _ hres)
      (RingEquiv.ofBijective _ hbij) fun c ↦ ?_
    obtain ⟨o, rfl⟩ := residue_surjective c
    simp only [RingEquiv.ofBijective_apply]
    rw [FundamentalInequality.residueAlgebra_algebraMap_residue,
      FundamentalInequality.residueAlgebra_algebraMap_residue]
    refine (FundamentalInequality.residueAlgebra_algebraMap_residue (huv i) _).trans
      (Eq.trans ?_ (FundamentalInequality.residueAlgebra_algebraMap_residue (hu i) _).symm)
    exact congrArg (residue (u i)) (Subtype.ext (RingHom.congr_fun hcomm o))
  refine ⟨fun i j hij ↦ hinj ?_, fun i ↦ (hϖ i).exists_valuation_eq (huv i) (hu i), fun i ↦ ?_,
    fun i ↦ hgenus i ▸ hpos i, ?_, hcomp', fun ζ hζ ↦ ?_⟩
  · rw [← huv i, ← huv j]
    exact congrArg (ValuationSubring.comap · (algebraMap F FL)) hij
  · obtain ⟨ζ, hζ⟩ := hcomp' i
    exact 𝒳'.isFunctionField_residueField ηL hηL (hu i) hζ
  · rw [← Finset.sum_congr rfl fun i _ ↦ hgenus i, hsum]
    let : Algebra K FL := ((algebraMap L FL).comp (algebraMap K L)).toAlgebra
    have : IsScalarTower K L FL := .of_algebraMap_eq' rfl
    have : IsScalarTower K F FL := .of_algebraMap_eq' hcomm.symm
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    rw [Standard.FunctionFieldStrictHenselian.genus_eq hF hFL hadj, genus_eq_tauCeti]
  · obtain ⟨i, hi⟩ := hall _ (isComponentPoint_map hO' p hp hζ)
    exact ⟨i, key ζ hζ i hi⟩

end SectionConjecture.SmoothProjCurve
