import SectionConjecture.Standard.IdeleClassFormation.RestrictedIdeles
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# Comparing the two descriptions of S-units

The diagonal subgroup in `restrictedIdeleShortExact` is defined by valuations in finite
layers. The module `unitsS` uses integrality after multiplication by a power of the
product of the rational primes in `S`. We compare them first over a number field,
then over the extension unramified outside `S`.
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain NumberField PartI TauCeti TauCeti.ClassFieldTheory
open IsDedekindDomain.HeightOneSpectrum

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)

/-- The finite places of K above the rational primes in S. -/
def placesAboveS : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | (∏ p ∈ S.filter Nat.Prime, (p : 𝓞 K)) ∈ v.asIdeal}

omit [NumberField K] in
/-- The allowed primes pull back to the allowed primes in every finite layer. -/
theorem primesAbove_placesAboveS (E : Type) [Field E] [NumberField E] [Algebra K E] :
    primesAbove (𝓞 K) (𝓞 E) (placesAboveS K S) = placesAboveS E S := by
  ext w
  rw [mem_primesAbove_iff]
  simp only [placesAboveS, Set.mem_ofPred_eq, under_asIdeal, Ideal.under, Ideal.mem_comap,
    map_prod, map_natCast]

variable {K}

/-- If `x` is integral at the primes away from `d`, every prime containing its
denominator ideal contains `d`, so a power of `d` clears its denominators. -/
theorem exists_pow_mul_isIntegral_iff (d : 𝓞 K) (x : K) :
    (∃ k : ℕ, IsIntegral ℤ ((d : K) ^ k * x)) ↔
      ∀ w : HeightOneSpectrum (𝓞 K), d ∉ w.asIdeal → w.valuation K x ≤ 1 := by
  constructor
  · rintro ⟨k, hk⟩ w hw
    have h := w.valuation_le_one (K := K) (⟨_, hk⟩ : 𝓞 K)
    change w.valuation K ((d : K) ^ k * x) ≤ 1 at h
    have hd : w.valuation K d = 1 := (w.valuation_eq_one_iff_notMem).2 hw
    rwa [map_mul, map_pow, hd, one_pow, one_mul] at h
  · intro hx
    have hd : d ∈ (Algebra.denIdeal K x : Ideal (𝓞 K)).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro P ⟨hle, hp⟩
      have hP : P ≠ ⊥ := fun h0 ↦ Algebra.denIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ hle))
      by_contra hd
      exact denIdeal_not_le K (hx ⟨P, hp, hP⟩ hd) hle
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hd
    obtain ⟨a, ha⟩ := (Algebra.mem_denIdeal_iff K).mp hk
    rw [map_pow] at ha
    refine ⟨k, ?_⟩
    change IsIntegral ℤ (algebraMap (𝓞 K) K d ^ k * x)
    rw [ha]
    exact a.property

/-- The project's denominator condition for S-units agrees with the valuation
condition in each finite layer. -/
theorem mem_sUnits_iff_mem_unit (x : Kˣ) :
    x ∈ sUnits K S ↔ x ∈ (placesAboveS K S).unit K := by
  let d : 𝓞 K := ∏ p ∈ S.filter Nat.Prime, (p : 𝓞 K)
  have hd : (d : K) = ∏ p ∈ S.filter Nat.Prime, (p : K) := by
    change algebraMap (𝓞 K) K _ = _
    simp [d]
  have hmul (a : K) (k : ℕ) (h : IsIntegral ℤ ((d : K) ^ k * a)) (l : ℕ) :
      IsIntegral ℤ ((d : K) ^ (l + k) * a) := by
    rw [pow_add, mul_assoc]
    exact (d.property.pow l).mul h
  change (∃ k : ℕ, IsIntegral ℤ ((∏ p ∈ S.filter Nat.Prime, (p : K)) ^ k * (x : K)) ∧
    IsIntegral ℤ ((∏ p ∈ S.filter Nat.Prime, (p : K)) ^ k * (↑x⁻¹ : K))) ↔ _
  rw [← hd, Set.mem_unit_iff]
  constructor
  · rintro ⟨k, h, h'⟩ w hw
    have hle := (exists_pow_mul_isIntegral_iff d (x : K)).1 ⟨k, h⟩ w hw
    have hinv := (exists_pow_mul_isIntegral_iff d (↑x⁻¹ : K)).1 ⟨k, h'⟩ w hw
    apply le_antisymm hle
    calc
      1 = w.valuation K (x : K) * w.valuation K (↑x⁻¹ : K) := by
        rw [← map_mul, Units.mul_inv, map_one]
      _ ≤ w.valuation K (x : K) := mul_le_of_le_one_right' hinv
  · intro h
    obtain ⟨k, hk⟩ := (exists_pow_mul_isIntegral_iff d (x : K)).2 fun w hw ↦ (h w hw).le
    obtain ⟨l, hl⟩ := (exists_pow_mul_isIntegral_iff d (↑x⁻¹ : K)).2 fun w hw ↦ by
      rw [Units.val_inv_eq_inv_val, map_inv₀, h w hw, inv_one]
    exact ⟨l + k, hmul _ k hk l, by rw [add_comm]; exact hmul _ l hl k⟩

/-- S-unit membership can be checked before or after a field extension. -/
theorem map_mem_sUnits_iff {F E : Type} [Field F] [Field E] [Algebra F E] (x : Fˣ) :
    Units.map (algebraMap F E).toMonoidHom x ∈ sUnits E S ↔ x ∈ sUnits F S := by
  have h (a : F) (k : ℕ) :
      IsIntegral ℤ ((∏ p ∈ S.filter Nat.Prime, (p : E)) ^ k * algebraMap F E a) ↔
        IsIntegral ℤ ((∏ p ∈ S.filter Nat.Prime, (p : F)) ^ k * a) := by
    rw [← isIntegral_algebraMap_iff (A := F) (B := E), map_mul, map_pow, map_prod]
    simp only [map_natCast]
  exact exists_congr fun k ↦ and_congr (h (x : F) k) (h (↑x⁻¹ : F) k)

local notation "Nₛ" => ramKernel K (SeparableClosure K) S

/-- An element of the separable closure fixed by inertia outside S belongs to a
finite Galois subfield fixed by the same groups. -/
theorem exists_layer_of_ramKernel_fixed (x : SeparableClosure K)
    (hx : ∀ σ ∈ Nₛ, σ x = x) :
    ∃ (E : IntermediateField K (SeparableClosure K)) (_ : NumberField E) (_ : IsGalois K E),
      Nₛ ≤ E.fixingSubgroup ∧ x ∈ E := by
  let F := IntermediateField.adjoin K {x}
  have : FiniteDimensional K F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hF : Nₛ ≤ F.fixingSubgroup := by
    apply (IntermediateField.le_iff_le _ _).1
    exact IntermediateField.adjoin_le_iff.2 <| Set.singleton_subset_iff.2 fun σ ↦ hx σ σ.2
  have hi : F.fixingSubgroup.FiniteIndex := by
    have : Finite (AbsoluteGaloisGroup K ⧸ F.fixingSubgroup) :=
      Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
    exact F.fixingSubgroup.finiteIndex_of_finite_quotient
  let V : OpenNormalSubgroup (AbsoluteGaloisGroup K) :=
    { toSubgroup := F.fixingSubgroup.normalCore
      isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
        (F.fixingSubgroup.normalCore_isClosed (InfiniteGalois.fixingSubgroup_isClosed F)) }
  refine ⟨classField K V, inferInstance, inferInstance, ?_, ?_⟩
  · rw [fixingSubgroup_classField]
    exact Subgroup.normal_le_normalCore.mpr hF
  · apply mem_classField.mpr
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff F σ).1
      (F.fixingSubgroup.normalCore_le hσ) x (IntermediateField.mem_adjoin_simple_self K x)

/-- The valuation-defined restricted units agree with the denominator-defined
S-units on fixed elements of the separable closure. -/
theorem mem_restrictedUnits_iff_mem_sUnits (u : FixedPoints.addSubgroup Nₛ (UnitsCoeff K)) :
    u ∈ restrictedUnits (S : Set ℕ) (placesAboveS K S) ↔
      (u : UnitsCoeff K).toMul ∈ sUnits (SeparableClosure K) S := by
  rw [mem_restrictedUnits_iff]
  constructor
  · rintro ⟨E, _, _, _, a, ha, hau⟩
    rw [primesAbove_placesAboveS, ← mem_sUnits_iff_mem_unit] at ha
    rw [← hau]
    exact (map_mem_sUnits_iff S a).mpr ha
  · intro hu
    obtain ⟨E, _, _, hE, hx⟩ := exists_layer_of_ramKernel_fixed S
      (K := K) u.1.toMul fun σ hσ ↦ congrArg (fun z : UnitsCoeff K ↦
        (z.toMul : SeparableClosure K)) (u.2 ⟨σ, hσ⟩)
    let a : Eˣ := Units.mk0 ⟨_, hx⟩ (fun h ↦ u.1.toMul.ne_zero (congrArg Subtype.val h))
    have ha : Units.map (algebraMap E (SeparableClosure K)).toMonoidHom a = u.1.toMul :=
      Units.ext rfl
    refine ⟨E, inferInstance, inferInstance, hE, a, ?_, congrArg Additive.ofMul ha⟩
    rwa [primesAbove_placesAboveS, ← mem_sUnits_iff_mem_unit, ← map_mem_sUnits_iff S
      (E := SeparableClosure K), ha]

open CategoryTheory

variable (K)

/-- Forget the S-unit condition, keeping the multiplicative group in additive notation. -/
def sUnitCoeffInclusion :
    SUnitCoeff (SeparableClosure K) S →+[AbsoluteGaloisGroup K] UnitsCoeff K :=
  { (sUnits (SeparableClosure K) S).subtype.toAdditive with
    map_smul' := fun _ _ ↦ rfl }

omit [NumberField K] in
/-- Forgetting the integrality condition is injective. -/
theorem sUnitCoeffInclusion_injective : Function.Injective (sUnitCoeffInclusion K S) :=
  fun _ _ h ↦ Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective h))

/-- The S-units on fixed points map into the restricted units of the full idèle sequence. -/
def unitsSToRestrictedUnits :
    FixedPoints.addSubgroup Nₛ (SUnitCoeff (SeparableClosure K) S) →+[GalS K (SeparableClosure K) S]
      restrictedUnits (S : Set ℕ) (placesAboveS K S) where
  toFun x := ⟨fixedPointsMap (sUnitCoeffInclusion K S) x,
    (mem_restrictedUnits_iff_mem_sUnits S _).mpr (Additive.toMul x.1).property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' g x := Subtype.ext (map_smul (fixedPointsMap (N := Nₛ)
    (sUnitCoeffInclusion K S)) g x)

/-- The fixed S-units give all restricted units, uniquely. -/
theorem bijective_unitsSToRestrictedUnits :
    Function.Bijective (unitsSToRestrictedUnits K S) := by
  refine ⟨fun _ _ h ↦ fixedPointsMap_injective (N := Nₛ) (sUnitCoeffInclusion_injective K S)
    (congrArg Subtype.val h), ?_⟩
  intro u
  let a : SUnitCoeff (SeparableClosure K) S :=
    Additive.ofMul ⟨u.1.1.toMul, (mem_restrictedUnits_iff_mem_sUnits S _).mp u.2⟩
  have ha : a ∈ FixedPoints.addSubgroup Nₛ (SUnitCoeff (SeparableClosure K) S) := by
    intro σ
    apply sUnitCoeffInclusion_injective K S
    exact u.1.2 σ
  exact ⟨⟨a, ha⟩, rfl⟩

/-- The units term in the project's idèle sequence coincides with the units term
in `restrictedIdeleShortExact` for the primes above S. -/
def unitsSComparison :
    unitsS K (SeparableClosure K) S ≅
      DiscreteMod.of (GalS K (SeparableClosure K) S)
        (restrictedUnits (S : Set ℕ) (placesAboveS K S)) := by
  have := continuousSMul_quotient_fixedPoints_addSubgroup Nₛ (SUnitCoeff (SeparableClosure K) S)
  let f := unitsSToRestrictedUnits K S
  let e := AddEquiv.ofBijective f.toAddMonoidHom (bijective_unitsSToRestrictedUnits K S)
  let g : restrictedUnits (S : Set ℕ) (placesAboveS K S) →+[GalS K (SeparableClosure K) S]
      FixedPoints.addSubgroup Nₛ (SUnitCoeff (SeparableClosure K) S) :=
    { e.symm.toAddMonoidHom with
      map_smul' := fun σ u ↦ e.injective <| by
        change e (e.symm (σ • u)) = f (σ • e.symm u)
        rw [e.apply_symm_apply, map_smul]
        exact congrArg (σ • ·) (e.apply_symm_apply u).symm }
  refine ⟨DiscreteMod.ofHom f, DiscreteMod.ofHom g, ?_, ?_⟩
  · ext x
    exact e.symm_apply_apply x
  · ext x
    exact e.apply_symm_apply x

end SectionConjecture.Standard
