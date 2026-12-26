/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude, Wentao Li
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.Cyclotomic
import SectionConjecture.Ported.TauCeti.Data.ZMod.Pow
import TauCeti.Data.ZMod.Units
import SectionConjecture.Ported.TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Norm
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.NumberTheory.LocalField.UnitsDecomposition
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Cyclotomic character of a local Artin symbol over ℚₚ

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Local/ExplicitCyclotomicSymbol/ArtinMap.lean`.
Includes coprimality of q and q ^ N - 1 from
`TauCeti/Data/Nat/GCD.lean`.
Includes Chinese remainder uniqueness and the order of the residue cardinality from
`TauCeti/Data/ZMod/Units.lean`.
Includes the two formulas for the exponent of an automorphism from
`TauCeti/RingTheory/RootsOfUnity/PrimitiveRoots.lean`.
Keeps the calculation on ℚₚ through the formula for the inverse of the unit part.
Uses earlier ports without the module system.
-/

noncomputable section

namespace Nat

/-- If `q > 1` and `N > 0`, then `q` is coprime to `q ^ N - 1`. -/
theorem coprime_pow_sub_one (q N : ℕ) (hq : 1 < q) (hN : N ≠ 0) :
    q.Coprime (q ^ N - 1) := by
  have hpow : 1 ≤ q ^ N := Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero N (Nat.ne_zero_of_lt hq))
  apply Nat.Coprime.of_dvd_left (dvd_pow_self q hN)
  exact (Nat.coprime_self_sub_right hpow).2 (Nat.coprime_one_right _)

end Nat

/-- **Chinese remainder uniqueness.** If `a` and `b` are coprime, two elements of `ZMod (a * b)`
with the same reductions modulo `a` and modulo `b` are equal. -/
theorem ZMod.eq_of_cast_eq_of_coprime {a b : ℕ} (h : a.Coprime b) {x y : ZMod (a * b)}
    (ha : (x.cast : ZMod a) = y.cast) (hb : (x.cast : ZMod b) = y.cast) : x = y := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  rw [ZMod.cast_intCast (dvd_mul_right a b), ZMod.cast_intCast (dvd_mul_right a b),
    ZMod.intCast_eq_intCast_iff_dvd_sub] at ha
  rw [ZMod.cast_intCast (dvd_mul_left b a), ZMod.cast_intCast (dvd_mul_left b a),
    ZMod.intCast_eq_intCast_iff_dvd_sub] at hb
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul]
  exact h.isCoprime.mul_dvd ha hb

namespace TauCeti.ZMod

/-- **The order of the residue-cardinality class.** If `q > 1` and `N > 0`, the class of `q` in
`(ZMod (q ^ N - 1))ˣ` has exact order `N`. This is the elementary arithmetic behind the choice of
cyclotomic modulus in Milne's global existence argument. -/
theorem orderOf_unitOfCoprime_pow_sub_one (q N : ℕ) (hq : 1 < q) (hN : N ≠ 0) :
    orderOf (ZMod.unitOfCoprime q (Nat.coprime_pow_sub_one q N hq hN)) = N := by
  let _ : NeZero (q ^ N - 1) := ⟨by
    have : 1 < q ^ N := one_lt_pow₀ hq hN
    omega⟩
  let m := q ^ N - 1
  let u := ZMod.unitOfCoprime q (Nat.coprime_pow_sub_one q N hq hN)
  have hpow : 1 ≤ q ^ N := Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero N (Nat.ne_zero_of_lt hq))
  have huN : u ^ N = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow]
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (q ^ N) 1 m).2 (Nat.ModEq.symm <|
        (Nat.modEq_iff_dvd' hpow).2 dvd_rfl)
  have hdvd : orderOf u ∣ N := orderOf_dvd_of_pow_eq_one huN
  apply Nat.dvd_antisymm hdvd
  by_contra hnot
  have hdle : orderOf u ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  have hdlt : orderOf u < N := lt_of_le_of_ne hdle fun h ↦ hnot (h.symm ▸ dvd_rfl)
  have hu := pow_orderOf_eq_one u
  have hmod : q ^ orderOf u ≡ 1 [MOD m] := by
    have hu' := congrArg Units.val hu
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hu'
    apply (ZMod.natCast_eq_natCast_iff (q ^ orderOf u) 1 m).1
    rw [Nat.cast_pow]
    simpa only [Nat.cast_one] using hu'
  have hqpow : 1 ≤ q ^ orderOf u := Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ (Nat.ne_zero_of_lt hq))
  have hm_dvd : m ∣ q ^ orderOf u - 1 :=
    (Nat.modEq_iff_dvd' hqpow).1 hmod.symm
  have hsmall : q ^ orderOf u - 1 < m := by
    dsimp [m]
    have := Nat.pow_lt_pow_right hq hdlt
    omega
  exact (Nat.not_dvd_of_pos_of_lt (by
    have hdpos := orderOf_pos u
    have : 1 < q ^ orderOf u := one_lt_pow₀ hq hdpos.ne'
    omega) hsmall) hm_dvd

end TauCeti.ZMod

/-- **The cyclotomic character from the action on `ζ`.** An automorphism raising the primitive
`m`-th root of unity `ζ` to the `k`-th power has cyclotomic character `k` modulo `m`. -/
theorem _root_.IsPrimitiveRoot.coe_autToPow_eq_natCast {K M : Type*} [CommRing K] [CommRing M]
    [IsDomain M] [Algebra K M] {m : ℕ} [NeZero m] {ζ : M} (hζ : IsPrimitiveRoot ζ m)
    {x : M ≃ₐ[K] M} {k : ℕ} (hx : x ζ = ζ ^ k) : (hζ.autToPow K x : ZMod m) = k := by
  rw [← ZMod.natCast_zmod_val (hζ.autToPow K x : ZMod m), ZMod.natCast_eq_natCast_iff]
  have hmod := (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.mp
    ((hζ.autToPow_spec K x).trans hx)
  simpa only [hζ.eq_orderOf] using hmod

/-- **The cyclotomic character modulo a divisor.** Let `d ∣ m`. An automorphism raising the
primitive `d`-th root of unity `ζ ^ (m / d)` to the `c`-th power has cyclotomic character
congruent to `c` modulo `d`. -/
theorem _root_.IsPrimitiveRoot.cast_autToPow_eq_natCast {K M : Type*} [CommRing K] [CommRing M]
    [IsDomain M] [Algebra K M] {m d : ℕ} [NeZero m] (hd : d ∣ m) {ζ : M}
    (hζ : IsPrimitiveRoot ζ m) {x : M ≃ₐ[K] M} {c : ℕ}
    (hx : x (ζ ^ (m / d)) = (ζ ^ (m / d)) ^ c) :
    ((hζ.autToPow K x : ZMod m).cast : ZMod d) = c := by
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne m) hd⟩
  have ht := hζ.pow_of_dvd (Nat.div_ne_zero_iff_of_dvd hd |>.2 ⟨NeZero.ne m, NeZero.ne d⟩)
    (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_div_self hd (NeZero.ne m)] at ht
  -- Both `c` and the exponent of `x` on `ζ` are the exponent of `x` on `ζ ^ (m / d)`.
  rw [ZMod.cast_eq_val, ← ht.coe_autToPow_eq_natCast (K := K) hx,
    ht.coe_autToPow_eq_natCast (K := K) (k := (hζ.autToPow K x : ZMod m).val)]
  rw [map_pow, ← hζ.autToPow_spec K x, ← pow_mul, ← pow_mul, mul_comm]

namespace TauCeti.ClassFieldTheory

variable (p : ℕ) [Fact p.Prime]

/-- Let `g ∈ G_{ℚ_p}` represent the Artin symbol of `x`, and let `ρ ∈ G_{ℚ_p}` act on the `m`-th
roots of unity through the explicit symbol `cyclotomicSymbol m p x`. Then `ρ` fixes every finite
Galois extension of `ℚ_p` inside `ℚ_p(μ_m)` that `g` fixes. -/
private theorem apply_eq_self_of_mk_eq_artinMap_of_fixes {x : ℚ_[p]ˣ}
    (g : Field.absoluteGaloisGroup ℚ_[p])
    (hg : (g : Field.absoluteGaloisGroupAbelianization ℚ_[p]) = artinMap ℚ_[p] x)
    (m : ℕ) [NeZero m] (ρ : Field.absoluteGaloisGroup ℚ_[p])
    (hρ : ∀ z : AlgebraicClosure ℚ_[p], z ^ m = 1 →
      ρ.toRingEquiv z = z ^ ((cyclotomicSymbol m p x : ZMod m).val))
    (M : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] M]
    [IsGalois ℚ_[p] M]
    (hM : M ≤ IntermediateField.adjoin ℚ_[p] {z : AlgebraicClosure ℚ_[p] | z ^ m = 1})
    (hgM : ∀ z : M, DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) g
      (z : AlgebraicClosure ℚ_[p]) = z) (z : M) :
    ρ.toRingEquiv (z : AlgebraicClosure ℚ_[p]) = z := by
  obtain ⟨y, hy⟩ := mem_normGroup_iff.1 (mem_normGroup_of_mk_eq_artinMap_of_fixes ℚ_[p] g hg M hgM)
  obtain rfl : Units.map (Algebra.norm ℚ_[p] : M →* ℚ_[p]) y = x := Units.ext hy
  exact cyclotomicSymbol_norm_fixes p m M hM y ρ hρ z

/- Proof sketch. Fix `u ∈ ℤ_pˣ` and `n`, put `f = φ(pⁿ)`, `N = p ^ f - 1` and `E = ℚ_p(μ_{pⁿN})`,
and let `g` represent the Artin symbol of the uniformizer `p u`. Then `g` acts on `μ_N` as
arithmetic Frobenius `ζ ↦ ζ ^ p`, and `p u` is a norm from the fixed field `M` of `g` in `E` by
finite local reciprocity. Some `ρ ∈ G_{ℚ_p}` has cyclotomic character `u⁻¹` and also acts on `μ_N`
by `ζ ↦ ζ ^ p`; it acts on `μ_{pⁿN}` through `cyclotomicSymbol (pⁿN) p (p u)`, so it fixes `M`
(`TauCeti.cyclotomicSymbol_norm_fixes`), and on `E` it is a power `g ^ k`. Comparing the actions
on `μ_N`, where `p` has order exactly `f`, gives `k ≡ 1 mod f`; since the action of `g` on `μ_{pⁿ}`
has order dividing `f`, `g` and `ρ` agree on `μ_{pⁿ}`. -/

/-- **The comparison at a finite level.** If `g ∈ G_{ℚ_p}` represents the Artin symbol of `p u`,
`u ∈ ℤ_pˣ`, then `g` acts on the roots of unity of order `pⁿ` through `u⁻¹`. -/
private theorem toZModPow_localCyclotomicCharacter_of_mk_eq_artinMap {u : ℤ_[p]ˣ} {x : ℚ_[p]ˣ}
    (hx : (x : ℚ_[p]) = p * (u : ℤ_[p])) (g : Field.absoluteGaloisGroup ℚ_[p])
    (hg : (g : Field.absoluteGaloisGroupAbelianization ℚ_[p]) = artinMap ℚ_[p] x)
    (n : ℕ) :
    PadicInt.toZModPow n (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) =
      PadicInt.toZModPow n ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  have hp := (Fact.out : p.Prime)
  -- The level `m = pⁿ N`, with `N = p ^ f - 1` and `f = φ(pⁿ)`.
  set f := (p ^ n).totient
  have hf : f ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos n)).ne'
  set N := p ^ f - 1
  have hN : N ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hf hp.one_lt)
  set m := p ^ n * N
  have : NeZero m := ⟨mul_ne_zero (pow_ne_zero n hp.ne_zero) hN⟩
  have hpN : p.Coprime N := Nat.coprime_pow_sub_one p f hp.one_lt hf
  have hcop : (p ^ n).Coprime N := hpN.pow_left n
  have hdN : N ∣ m := dvd_mul_left N _
  have hdP : p ^ n ∣ m := dvd_mul_right _ N
  -- `p u` is a uniformizer, so `g` is an arithmetic Frobenius lift: it raises the `N`-th roots of
  -- unity to the `p`-th power.
  have hv : (x : ℚ_[p]).valuation = 1 := by
    simp [hx, Padic.valuation_mul, hp.ne_zero, PadicInt.valuation_eq_zero_of_isUnit u.isUnit]
  have hπ : IsUniformizer ℚ_[p] x := by
    rw [isUniformizer_def, ← ofAdd_toAdd (normalizedValuation ℚ_[p] x),
      _root_.Padic.toAdd_normalizedValuation_eq_valuation, hv]
  have hgF := isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer ℚ_[p] hπ g hg
  have hgN (t : AlgebraicClosure ℚ_[p]) (ht : t ^ N = 1) :
      DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) g t = t ^ p := by
    have hpow : t ^ p ^ f = t := by
      rw [← Nat.sub_add_cancel (Nat.one_le_pow f p hp.pos), pow_succ, ht, one_mul]
    simpa using isArithFrobeniusLift_iff.1 hgF t f hf (by simpa using hpow)
  -- An element `ρ` with cyclotomic character `u⁻¹` that also raises the `N`-th roots of unity to
  -- the `p`-th power.
  obtain ⟨ρ, hρχ, hρN⟩ := exists_localCyclotomicCharacter_eq_and_apply_of_pow_eq_one p u⁻¹ hf
  -- The cyclotomic field `E = ℚ_p(μ_m)`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ_[p]) m
  let E := IntermediateField.adjoin ℚ_[p] {ζ}
  have : IsCyclotomicExtension {m} ℚ_[p] E := hζ.intermediateField_adjoin_isCyclotomicExtension _
  have : FiniteDimensional ℚ_[p] E := IsCyclotomicExtension.finiteDimensional {m} ℚ_[p] E
  have : IsAbelianGalois ℚ_[p] E := IsCyclotomicExtension.isAbelianGalois {m} ℚ_[p] E
  set ζ' : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩
  have hζ' : IsPrimitiveRoot ζ' m := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  set gE := AlgEquiv.restrictNormalHom E g
  set ρE := AlgEquiv.restrictNormalHom E ρ
  -- The action of `κ ∈ G_{ℚ_p}` on the `d`-th roots of unity, for `d ∣ m`, determines the
  -- reduction modulo `d` of the exponent of its restriction to `E`.
  have hcast {d c : ℕ} (hd : d ∣ m) (κ : Field.absoluteGaloisGroup ℚ_[p])
      (hκ : ∀ t : AlgebraicClosure ℚ_[p], t ^ d = 1 →
        DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) κ t = t ^ c) :
      ((hζ'.autToPow ℚ_[p] (AlgEquiv.restrictNormalHom E κ) : ZMod m).cast : ZMod d) = c :=
    hζ'.cast_autToPow_eq_natCast hd <| Subtype.ext <|
      (AlgEquiv.restrictNormalHom_apply E κ _).trans <| by
        rw [IntermediateField.coe_pow, IntermediateField.coe_pow]
        exact hκ _ (by rw [← pow_mul, Nat.div_mul_cancel hd, hζ.pow_eq_one])
  -- The reductions of the exponents of `g` and `ρ` modulo `pⁿ` and modulo `N`.
  have hgP : ((hζ'.autToPow ℚ_[p] gE : ZMod m).cast : ZMod (p ^ n)) =
      PadicInt.toZModPow n (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) := by
    rw [hcast hdP g fun t ht ↦ cyclotomicCharacter.spec p (AlgEquiv.toRingEquiv g) t ht,
      ZMod.natCast_zmod_val, localCyclotomicCharacter_apply]
  have hρP : ((hζ'.autToPow ℚ_[p] ρE : ZMod m).cast : ZMod (p ^ n)) =
      PadicInt.toZModPow n ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [hcast hdP ρ fun t ht ↦ cyclotomicCharacter.spec p (AlgEquiv.toRingEquiv ρ) t ht,
      ZMod.natCast_zmod_val, ← hρχ, localCyclotomicCharacter_apply]
  have hgN' : ((hζ'.autToPow ℚ_[p] gE : ZMod m).cast : ZMod N) = p := hcast hdN g hgN
  have hρN' : ((hζ'.autToPow ℚ_[p] ρE : ZMod m).cast : ZMod N) = p := hcast hdN ρ hρN
  -- The reductions of the explicit symbol of `p u` modulo `pⁿ` and modulo `N`.
  have hsP : ZMod.unitsMap hdP (cyclotomicSymbol m p x) =
      (Units.map (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)).toMonoidHom u)⁻¹ :=
    unitsMap_cyclotomicSymbol_primePow m p hdP x 1 u (by simp [hx])
  have hsN : ZMod.unitsMap hdN (cyclotomicSymbol m p x) = ZMod.unitOfCoprime p hpN := by
    simpa using unitsMap_cyclotomicSymbol_of_coprime m p hdN hpN x 1 u (by simp [hx])
  -- `ρ` acts on the `m`-th roots of unity through the explicit symbol of `p u`, as the two agree
  -- modulo the coprime factors `pⁿ` and `N` of `m`.
  set r := hζ'.autToPow ℚ_[p] ρE
  have hrs : (r : ZMod m) = cyclotomicSymbol m p x := by
    refine ZMod.eq_of_cast_eq_of_coprime hcop ?_ ?_
    · rw [hρP, ← ZMod.unitsMap_val hdP, hsP]
      simp
    · rw [hρN', ← ZMod.unitsMap_val hdN, hsN, ZMod.coe_unitOfCoprime]
  have hρm (z : AlgebraicClosure ℚ_[p]) (hz : z ^ m = 1) :
      ρ.toRingEquiv z = z ^ ((cyclotomicSymbol m p x : ZMod m).val) := by
    have hρζ :
        DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) ρ ζ = ζ ^ (r : ZMod m).val := by
      rw [← AlgEquiv.restrictNormalHom_apply E ρ ζ', ← hζ'.autToPow_spec ℚ_[p],
        IntermediateField.coe_pow]
    exact hrs ▸ hζ.map_eq_pow (ρ.toRingEquiv : AlgebraicClosure ℚ_[p] →+* _) hρζ hz
  -- The fixed field `M` of `g` in `E`. By local reciprocity `p u` is a norm from `M`, so `ρ` fixes
  -- `M` and its restriction to `E` is a power of that of `g`.
  let M : IntermediateField ℚ_[p] E := IntermediateField.fixedField (Subgroup.zpowers gE)
  have : IsGalois ℚ_[p] M := IsGalois.of_fixedField_normal_subgroup _
  have : FiniteDimensional ℚ_[p] (M.map E.val) :=
    (M.equivMap E.val).toLinearEquiv.finiteDimensional
  have : IsGalois ℚ_[p] (M.map E.val) := IsGalois.of_algEquiv (M.equivMap E.val)
  have hME : M.map E.val ≤ IntermediateField.adjoin ℚ_[p] {z | z ^ m = 1} := by
    rintro _ ⟨z, -, rfl⟩
    exact IntermediateField.adjoin.mono ℚ_[p] {ζ} {z | z ^ m = 1}
      (Set.singleton_subset_iff.2 hζ.pow_eq_one) (z : E).2
  have hgM :
      ∀ z : M.map E.val, DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) g
        (z : AlgebraicClosure ℚ_[p]) = z := by
    rintro ⟨_, z, hz, rfl⟩
    exact (AlgEquiv.restrictNormalHom_apply E g z).symm.trans
      (congrArg Subtype.val ((IntermediateField.mem_fixedField_iff _ _).1 hz gE
        (Subgroup.mem_zpowers gE)))
  have hρE : ρE ∈ Subgroup.zpowers gE := by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers gE),
      IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact Subtype.ext ((AlgEquiv.restrictNormalHom_apply E ρ z).trans
      (apply_eq_self_of_mk_eq_artinMap_of_fixes p g hg m ρ hρm (M.map E.val) hME hgM
        ⟨z, z, hz, rfl⟩))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hρE
  set a := hζ'.autToPow ℚ_[p] gE
  have hra : r = a ^ k := by simp only [r, a, ← hk, map_zpow]
  -- Modulo `N`, both act as `p`, which has order `f`; so `k ≡ 1` modulo `f`.
  have hqN : ZMod.unitsMap hdN a = ZMod.unitOfCoprime p hpN :=
    Units.ext (by rw [ZMod.unitsMap_val, hgN', ZMod.coe_unitOfCoprime])
  have hqN' : ZMod.unitsMap hdN r = ZMod.unitOfCoprime p hpN :=
    Units.ext (by rw [ZMod.unitsMap_val, hρN', ZMod.coe_unitOfCoprime])
  obtain ⟨j, hj⟩ : (f : ℤ) ∣ k - 1 := by
    rw [← TauCeti.ZMod.orderOf_unitOfCoprime_pow_sub_one p f hp.one_lt hf,
      orderOf_dvd_iff_zpow_eq_one, zpow_sub_one, mul_inv_eq_one]
    convert (hqN'.symm.trans (by rw [hra, map_zpow, hqN])).symm
  -- Modulo `pⁿ`, the class of `g` has order dividing `f = φ(pⁿ)`, so `r` and `a` agree there.
  have hkj : k = f * j + 1 := by omega
  have hP : ZMod.unitsMap hdP r = ZMod.unitsMap hdP a := by
    rw [hra, map_zpow, hkj, zpow_add_one, zpow_mul, zpow_natCast,
      ZMod.pow_totient, one_zpow, one_mul]
  rw [← hgP, ← hρP, ← ZMod.unitsMap_val hdP, ← ZMod.unitsMap_val hdP, hP]

/-- **The cyclotomic character of the Artin symbols of `ℚ_p`.** If `x = pᵏ u` with `u ∈ ℤ_pˣ`, the
`p`-adic cyclotomic character of the absolute Artin symbol of `x` is `u⁻¹`:

```text
χ_cyc (Art_{ℚ_p} (pᵏ u)) = u⁻¹.
```

So the Artin symbol of `x` acts on the roots of unity of `p`-power order through the inverse of the
unit part of `x`, exactly as the explicit symbol `cyclotomicSymbol` prescribes. -/
theorem abelianizedLocalCyclotomicCharacter_artinMap_padic {x : ℚ_[p]ˣ} {k : ℤ} {u : ℤ_[p]ˣ}
    (hx : (x : ℚ_[p]) = (p : ℚ_[p]) ^ k * (u : ℤ_[p])) :
    abelianizedLocalCyclotomicCharacter p ℚ_[p] (artinMap ℚ_[p] x) = u⁻¹ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set π : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) hp0
  -- The Artin symbol of `p` has trivial cyclotomic character, so it suffices to treat `p u`.
  have hπ : abelianizedLocalCyclotomicCharacter p ℚ_[p] (artinMap ℚ_[p] π) = 1 := by
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap ℚ_[p] π)
    rw [← hτ, abelianizedLocalCyclotomicCharacter_mk,
      localCyclotomicCharacter_artinMap_padic_uniformizer p τ hτ]
  set y : ℚ_[p]ˣ := π * Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom u
  have hxy : x = π ^ (k - 1) * y := Units.ext <| by
    simp [y, π, hx, zpow_sub_one₀ hp0, mul_assoc, inv_mul_cancel_left₀ hp0]
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinMap ℚ_[p] y)
  have hgu : localCyclotomicCharacter p ℚ_[p] g = u⁻¹ := Units.ext <| PadicInt.ext_of_toZModPow.1
    (toZModPow_localCyclotomicCharacter_of_mk_eq_artinMap p (by simp [y, π]) g hg)
  rw [hxy, map_mul, map_zpow, map_mul, map_zpow, hπ, one_zpow, one_mul, ← hg,
    abelianizedLocalCyclotomicCharacter_mk, hgu]

end TauCeti.ClassFieldTheory
