/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.ArtinMap
import TauCeti.NumberTheory.LocalField.Padic
import SectionConjecture.Ported.TauCeti.Cyclotomic.Abelianization
import Mathlib.NumberTheory.Cyclotomic.Gal
import SectionConjecture.Ported.TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.GroupTheory.OrderOfElement.Basic
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import SectionConjecture.Ported.TauCeti.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import SectionConjecture.Ported.TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Cyclotomic characters of local Artin symbols

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Local/Cyclotomic.lean`.
Includes the action and generation lemmas for Frobenius lifts from
`TauCeti/NumberTheory/LocalField/Unramified/Inertia/Basic.lean`.
Includes surjectivity of the cyclotomic character over ℚₚ from
`TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/Cyclotomic/Surjectivity.lean`.
Includes the fact that the residue prime is a uniformizer from
`TauCeti/NumberTheory/LocalField/Padic.lean`.
Keeps the formulas away from the residue characteristic, their functoriality, the action
of the symbol of `p` over ℚₚ and the prescription lemma. Uses the arithmetic normalization
for the finite Artin symbol and the earlier ports without the module system.
The Frobenius calculation uses the pinned finite extension valuation and topology.
-/

noncomputable section

namespace TauCeti.IsArithFrobeniusLift

open _root_.ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {σ : Field.absoluteGaloisGroup K}

/-- **A Frobenius lift restricts to the Frobenius of each finite unramified level.** On the
unramified extension `K_f` of degree `f` inside `K^{alg}`, an arithmetic Frobenius lift acts as the
arithmetic Frobenius of `K_f / K`. This holds for any structure of nonarchimedean local field on
`K_f` compatible with `K`. -/
theorem restrictNormalHom_unramifiedExtension_eq_frobeniusAlgEquiv
    (hσ : IsArithFrobeniusLift K σ) {f : ℕ}
    [ValuativeRel (unramifiedExtension K (AlgebraicClosure K) f)]
    [TopologicalSpace (unramifiedExtension K (AlgebraicClosure K) f)]
    [IsNonarchimedeanLocalField (unramifiedExtension K (AlgebraicClosure K) f)]
    [ValuativeExtension K (unramifiedExtension K (AlgebraicClosure K) f)]
    [IsUnramified K (unramifiedExtension K (AlgebraicClosure K) f)] :
    AlgEquiv.restrictNormalHom (unramifiedExtension K (AlgebraicClosure K) f) σ =
      frobeniusAlgEquiv (K := K) (L := unramifiedExtension K (AlgebraicClosure K) f) := by
  ext ⟨x, hx⟩
  refine (AlgEquiv.restrictNormalHom_apply _ σ _).trans ?_
  rw [← coe_maximalUnramifiedFrobenius_apply_of_mem hx, ← isArithFrobeniusLift_def.1 hσ,
    restrictMaximalUnramifiedHom_coe_apply]

/-- **A Frobenius lift generates the Galois group of each finite unramified level.** For `f ≠ 0`,
the restriction of an arithmetic Frobenius lift to the unramified extension `K_f` of degree `f`
inside `K^{alg}` generates `Gal(K_f/K)`. -/
theorem zpowers_restrictNormalHom_unramifiedExtension (hσ : IsArithFrobeniusLift K σ) {f : ℕ}
    (hf : f ≠ 0) :
    Subgroup.zpowers
      (AlgEquiv.restrictNormalHom (unramifiedExtension K (AlgebraicClosure K) f) σ) = ⊤ := by
  set F := unramifiedExtension K (AlgebraicClosure K) f
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) F
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) F
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) F
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) F
  have : IsUnramified K F := isUnramified_unramifiedExtension hf
  rw [hσ.restrictNormalHom_unramifiedExtension_eq_frobeniusAlgEquiv, zpowers_frobeniusAlgEquiv]

end TauCeti.IsArithFrobeniusLift

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- **The cyclotomic character of `G_{ℚ_p}` is surjective**, because every cyclotomic polynomial
`Φ_{p^n}` is irreducible over `ℚ_p`. -/
theorem surjective_localCyclotomicCharacter_ratPadic :
    Function.Surjective (localCyclotomicCharacter p ℚ_[p]) :=
  localCyclotomicCharacter_surjective_of_irreducible (irreducible_cyclotomic_prime_pow_ratPadic p)

end TauCeti

namespace TauCeti.Padic

open _root_.ValuativeRel IsNonarchimedeanLocalField
open scoped WithZero

variable (p : ℕ) [Fact p.Prime]

/-- The residue prime `p` is a uniformizer of `ℚ_[p]`. -/
theorem isUniformizer_natCast_self :
    IsUniformizer ℚ_[p]
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) := by
  rw [isUniformizer_def]
  apply Multiplicative.toAdd.injective
  rw [_root_.Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0, _root_.Padic.valuation_p,
    toAdd_ofAdd]

end TauCeti.Padic

namespace TauCeti.ClassFieldTheory

open Polynomial _root_.ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The `p`-adic cyclotomic character of an Artin symbol, `p` away from the residue
characteristic.** Let `q` be the cardinality of the residue field of `K`, let `u ∈ ℤ_pˣ` be the
unit `q`, and let `x ∈ Kˣ`. Then the `p`-adic cyclotomic character of the absolute Artin symbol
of `x` is `q ^ v_K(x)`:

```text
χ_p (Art_K x) = q ^ v_K(x).
```

That `q` is a unit of `ℤ_[p]` forces `p` to differ from the residue characteristic. -/
theorem abelianizedLocalCyclotomicCharacter_artinMap {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : (u : ℤ_[p]) = Nat.card 𝓀[K]) (x : Kˣ) :
    abelianizedLocalCyclotomicCharacter p K (artinMap K x) =
      u ^ (normalizedValuation K x).toAdd := by
  -- `q` is a power of the residue characteristic and a `p`-adic unit, so `p` is prime to it.
  have hp : p.Coprime (ringChar 𝓀[K]) := by
    refine (Nat.coprime_primes Fact.out (CharP.prime_ringChar 𝓀[K])).2 fun hpq ↦ ?_
    let _ := Fintype.ofFinite 𝓀[K]
    obtain ⟨d, -, hd⟩ := FiniteField.card 𝓀[K] (ringChar 𝓀[K])
    have h0 : PadicInt.toZMod (u : ℤ_[p]) = 0 := by
      rw [hu, map_natCast, Nat.card_eq_fintype_card, hd, ← hpq, Nat.cast_pow, ZMod.natCast_self,
        zero_pow d.ne_zero]
    exact not_isUnit_zero (h0 ▸ u.isUnit.map PadicInt.toZMod)
  -- Write `x = w * π ^ n` with `w` a unit and `π` a uniformizer.
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπ : IsUniformizer K (Units.mk0 (ϖ : K) fun h ↦ hϖ.ne_zero (Subtype.ext h)) :=
    (isUniformizer_iff_exists_irreducible K _).2 ⟨ϖ, hϖ, rfl⟩
  obtain ⟨w, n, hw, hx⟩ := exists_eq_mul_zpow_of_irreducible hϖ x
  -- The symbol of `π` is represented by a Frobenius lift, that of `w` by an element of inertia.
  obtain ⟨φ, hφ⟩ := QuotientGroup.mk_surjective
    (artinMap K (Units.mk0 (ϖ : K) fun h ↦ hϖ.ne_zero (Subtype.ext h)))
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap K w)
  have hφu : localCyclotomicCharacter p K φ = u := Units.ext <|
    ((isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer K hπ φ hφ).coe_localCyclotomicCharacter
      p hp).trans hu.symm
  have hτ1 : localCyclotomicCharacter p K τ = 1 :=
    localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup p hp
      (mem_inertiaSubgroup_of_mk_eq_artinMap K w hw τ hτ)
  have hart : artinMap K x =
      ((τ * φ ^ n : Field.absoluteGaloisGroup K) : Field.absoluteGaloisGroupAbelianization K) := by
    simp [hx, hτ, hφ]
  rw [hart, abelianizedLocalCyclotomicCharacter_mk, map_mul, map_zpow, hτ1, hφu, one_mul]
  subst x
  simp [(normalizedValuation_eq_one_iff w).2 hw, normalizedValuation_irreducible hϖ]

/-- **The cyclotomic character of the Artin symbol of a norm.** Let `L/K` be a finite separable
extension of nonarchimedean local fields. The absolute Artin symbol of `x ∈ Lˣ` and that of its
norm `N_{L/K} x` have the same `p`-adic cyclotomic character:

```text
χ_L (Art_L x) = χ_K (Art_K (N_{L/K} x)).
```

This reduces the cyclotomic character of the Artin symbols of a finite extension of `ℚ_p` to those
of `ℚ_p` itself. -/
theorem abelianizedLocalCyclotomicCharacter_artinMap_norm (p : ℕ) [Fact p.Prime] {L : Type}
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] (x : Lˣ) :
    abelianizedLocalCyclotomicCharacter p L (artinMap L x) =
      abelianizedLocalCyclotomicCharacter p K (artinMap K (Algebra.normUnits K x)) := by
  let iota : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap L x)
  rw [← hτ, ← artinMap_norm L iota x τ hτ, abelianizedLocalCyclotomicCharacter_mk,
    abelianizedLocalCyclotomicCharacter_mk, localCyclotomicCharacter_absoluteGaloisGroupExtend]

/-- **The cyclotomic character of Artin symbols is natural in the local field.** For a continuous
isomorphism `e : K ≃+* K'` of nonarchimedean local fields, the absolute Artin symbols of `x ∈ Kˣ`
and of `e x ∈ K'ˣ` have the same `p`-adic cyclotomic character:

```text
χ_K (Art_K x) = χ_{K'} (Art_{K'} (e x)).
```

This is how the cyclotomic character of Artin symbols is computed in a model of a local field,
such as `ℚ_[p]` for a completion of `ℚ`. -/
theorem abelianizedLocalCyclotomicCharacter_artinMap_congr (p : ℕ) [Fact p.Prime] {K' : Type}
    [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
    (e : K ≃+* K') (he : Continuous e) (x : Kˣ) :
    abelianizedLocalCyclotomicCharacter p K (artinMap K x) =
      abelianizedLocalCyclotomicCharacter p K' (artinMap K' (Units.map e.toMonoidHom x)) := by
  -- Regard `K` as an extension of degree one of `K'` along `e⁻¹`, whose norm is `e`.
  let _ : Algebra K' K := e.symm.toRingHom.toAlgebra
  let eA : K' ≃ₐ[K'] K := AlgEquiv.ofRingEquiv (f := e.symm) fun _ ↦ rfl
  have : FiniteDimensional K' K := eA.toLinearEquiv.finiteDimensional
  have : Algebra.IsSeparable K' K := Algebra.IsSeparable.of_algHom K' K' eA.symm.toAlgHom
  have : ValuativeExtension K' K := ⟨fun a b ↦ by
    rw [RingHom.algebraMap_toAlgebra, ← e.toRingHom.map_vle_map_iff_of_continuous he]
    simp⟩
  have hnorm : Algebra.normUnits K' x = Units.map e.toMonoidHom x := by
    ext
    rw [Algebra.coe_normUnits, ← eA.apply_symm_apply (x : K), Algebra.norm_eq_of_algEquiv,
      Algebra.norm_self, MonoidHom.id_apply, Units.coe_map]
    -- `eA⁻¹` is `e` as a function.
    rfl
  rw [abelianizedLocalCyclotomicCharacter_artinMap_norm K' p x, hnorm]

/-! ### The Artin symbol of `p` on roots of unity of `p`-power order -/

variable (p : ℕ) [Fact p.Prime]

/-- A lift `σ` of the Artin symbol of `p` over `ℚ_[p]` fixes every root of unity of `p`-power order
in the separable closure: such a root lies in `ℚ_p(ζ)` for a primitive `p^(n+2)`-th root of unity
`ζ`, and `p = N(ζ - 1)` is a norm from `ℚ_p(ζ)`. -/
private theorem absoluteGaloisGroupRestrictEquiv_artinMap_padic_apply_of_pow_eq_one
    (σ : Field.absoluteGaloisGroup ℚ_[p])
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]) = artinMap ℚ_[p]
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))
    {n : ℕ} {t : SeparableClosure ℚ_[p]} (ht : t ^ p ^ n = 1) :
    absoluteGaloisGroupRestrictEquiv ℚ_[p] σ t = t := by
  have hp := (Fact.out : p.Prime)
  -- Work at level `p ^ (n + 2) ≠ 2`, where `N(ζ - 1) = p` holds for every prime `p`.
  set m := p ^ (n + 2)
  have hm : 2 ^ 2 ≤ m :=
    (Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
  have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure ℚ_[p]) m
  let E := IntermediateField.adjoin ℚ_[p] {ζ}
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ_[p] E
  have := IsCyclotomicExtension.isGalois {m} ℚ_[p] E
  set ζ' : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩
  have hζ' : IsPrimitiveRoot ζ' m := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  have hnorm := hζ'.sub_one_norm_isPrimePow (hp.isPrimePow.pow (by omega))
    (irreducible_cyclotomic_prime_pow_ratPadic p (n + 2)) (by omega)
  rw [hp.pow_minFac (by omega)] at hnorm
  have hne : ζ' - 1 ≠ 0 := sub_ne_zero.2 (hζ'.ne_one (by omega))
  have hmem : Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 hp.ne_zero) ∈ normGroup ℚ_[p] E :=
    mem_normGroup_iff.2 ⟨Units.mk0 _ hne, by simp [hnorm]⟩
  -- The restriction of `σ` to `ℚ_p(ζ)` represents the Artin symbol of the norm `p`, which is
  -- trivial, and `Gal(ℚ_p(ζ)/ℚ_p)` embeds in `(ℤ/mℤ)ˣ` through its action on `ζ`.
  have hres := (artinMap_restrict ℚ_[p] E E.val _ σ hσ).symm.trans
    ((arithmeticLocalArtinMap_eq_zero_iff ℚ_[p] E E.val _).2 hmem)
  have h1 : E.val.restrictNormalHom (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ) = 1 := by
    have h := congrArg (Abelianization.lift (hζ'.autToPow ℚ_[p])) (Additive.ofMul.injective hres)
    rw [Abelianization.lift_apply_of, map_one] at h
    exact hζ'.autToPow_injective ℚ_[p] (h.trans (map_one _).symm)
  have hfix : absoluteGaloisGroupRestrictEquiv ℚ_[p] σ ζ = ζ := by
    have h := E.val.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ) ζ'
    rw [h1] at h
    exact h.symm
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (k := m) (by
    rw [show m = p ^ n * p ^ 2 by ring, pow_mul, ht, one_pow])
  rw [map_pow, hfix]

/-- **The cyclotomic character of the Artin symbol of `p` over `ℚ_[p]`.** If `σ` in the absolute
Galois group of `ℚ_[p]` represents the absolute local Artin symbol of `p`, then
`χ_cyc(σ) = 1` for the `p`-adic cyclotomic character: `σ` fixes every root of unity of `p`-power
order, because `p` is a norm from every `ℚ_p(μ_{pⁿ})`. -/
theorem localCyclotomicCharacter_artinMap_padic_uniformizer (σ : Field.absoluteGaloisGroup ℚ_[p])
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]) = artinMap ℚ_[p]
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))) :
    localCyclotomicCharacter p ℚ_[p] σ = 1 := by
  rw [← cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv,
    ← map_one (cyclotomicCharacter (SeparableClosure ℚ_[p]) p)]
  exact cyclotomicCharacter_eq_of_forall_pow_eq_one p fun _ _ ht ↦
    absoluteGaloisGroupRestrictEquiv_artinMap_padic_apply_of_pow_eq_one p σ hσ ht

/-! ### Prescribing the cyclotomic character and the unramified action -/

/-- **Independent prescription of the cyclotomic character and the unramified action.** For
`u ∈ ℤ_pˣ` and `f ≠ 0` there is `ρ ∈ G_{ℚ_p}` whose `p`-adic cyclotomic character is `u` and which
raises every `(p ^ f − 1)`-st root of unity to the `p`-th power. -/
theorem exists_localCyclotomicCharacter_eq_and_apply_of_pow_eq_one (u : ℤ_[p]ˣ) {f : ℕ}
    (hf : f ≠ 0) :
    ∃ ρ : Field.absoluteGaloisGroup ℚ_[p], localCyclotomicCharacter p ℚ_[p] ρ = u ∧
      ∀ z : AlgebraicClosure ℚ_[p], z ^ (p ^ f - 1) = 1 →
        DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) ρ z = z ^ p := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective
    (artinMap ℚ_[p] (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 hp.ne_zero)))
  have hτχ := localCyclotomicCharacter_artinMap_padic_uniformizer p τ hτ
  have hτF := isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer ℚ_[p]
    (Padic.isUniformizer_natCast_self p) τ hτ
  have hτz (z : AlgebraicClosure ℚ_[p]) (hz : z ^ (p ^ f - 1) = 1) :
      DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) τ z = z ^ p := by
    -- The roots of unity of order `p ^ f - 1` are the nonzero roots of `X ^ (p ^ f) - X`.
    have hpow : z ^ p ^ f = z := by
      rw [← Nat.sub_add_cancel (Nat.one_le_pow f p hp.pos), pow_succ, hz, one_mul]
    simpa using isArithFrobeniusLift_iff.1 hτF z f hf (by simpa using hpow)
  have hF := unramifiedExtension_eq_adjoin_setOf_pow_eq_one (K := ℚ_[p])
    (Ω := AlgebraicClosure ℚ_[p]) hf
  rw [Padic.natCard_residueField] at hF
  set F := unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) f
  let r : Field.absoluteGaloisGroup ℚ_[p] →* Gal(F/ℚ_[p]) := AlgEquiv.restrictNormalHom F
  obtain ⟨ρ₀, hρ₀⟩ := surjective_localCyclotomicCharacter_ratPadic p u
  -- `τ` restricts to the Frobenius of `F`, which generates `Gal(F/ℚ_p)`.
  obtain ⟨j, hj⟩ : ∃ j : ℤ, r τ ^ j = r ρ₀ := Subgroup.mem_zpowers_iff.1
    ((hτF.zpowers_restrictNormalHom_unramifiedExtension hf).symm ▸ Subgroup.mem_top (r ρ₀))
  refine ⟨ρ₀ * (τ ^ j)⁻¹ * τ, ?_, fun z hz ↦ ?_⟩
  · rw [map_mul, map_mul, map_inv, map_zpow, hρ₀, hτχ, one_zpow, inv_one, mul_one, mul_one]
  · have hr : r (ρ₀ * (τ ^ j)⁻¹ * τ) = r τ := by
      rw [map_mul, map_mul, map_inv, map_zpow, ← hj, mul_inv_cancel, one_mul]
    have hzF : z ∈ F := hF.ge (IntermediateField.subset_adjoin _ _ hz)
    calc _ = (r (ρ₀ * (τ ^ j)⁻¹ * τ) ⟨z, hzF⟩ : AlgebraicClosure ℚ_[p]) :=
          (AlgEquiv.restrictNormalHom_apply F _ _).symm
      _ = (r τ ⟨z, hzF⟩ : AlgebraicClosure ℚ_[p]) := by rw [hr]
      _ = z ^ p := (AlgEquiv.restrictNormalHom_apply F τ _).trans (hτz z hz)

end TauCeti.ClassFieldTheory
