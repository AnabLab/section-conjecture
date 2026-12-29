/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import SectionConjecture.Ported.TauCeti.Cyclotomic.Abelianization
public import TauCeti.NumberTheory.Padics.PrincipalUnits
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Principal units and the cyclotomic character

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/Cyclotomic/Range.lean`.
Keeps the two membership results for the cyclotomic character and its abelianization.
-/

public section

open IntermediateField Polynomial

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]

/-- If `K` contains a primitive `p ^ n`-th root of unity, every value of the cyclotomic character
of `K` is a principal unit `≡ 1 mod p ^ n`. -/
theorem localCyclotomicCharacter_mem_unitsPrincipal {n : ℕ}
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ n)) (σ : Field.absoluteGaloisGroup K) :
    localCyclotomicCharacter p K σ ∈ unitsPrincipal p n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [unitsPrincipal_zero]
    exact Subgroup.mem_top _
  obtain ⟨ζ, hζ⟩ := hmu
  -- Every automorphism fixes `ζ`, so it acts on the `p ^ n`-th roots of unity by the exponent `1`.
  -- A primitive `p ^ n`-th root of unity in `K` with `n > 0` forces `p ≠ 0` in `K`, so the
  -- algebraic closure has all `p`-power roots of unity and the defining equation applies.
  have : NeZero (p : K) := ⟨fun h ↦ hζ.neZero'.out (by rw [Nat.cast_pow, h, zero_pow hn.ne'])⟩
  have hξ : IsPrimitiveRoot (algebraMap K (AlgebraicClosure K) ζ) (p ^ n) :=
    hζ.map_of_injective (algebraMap K (AlgebraicClosure K)).injective
  have hspec := cyclotomicCharacter.spec p (n := n) σ.toRingEquiv
    (algebraMap K (AlgebraicClosure K) ζ) hξ.pow_eq_one
  have hmod := ((hξ.isOfFinOrder (pow_ne_zero n hp.out.ne_zero)).pow_eq_pow_iff_modEq).mp
    (((pow_one _).trans (σ.commutes ζ).symm).trans hspec)
  rw [← hξ.eq_orderOf] at hmod
  rw [mem_unitsPrincipal_iff_toZModPow, localCyclotomicCharacter_apply]
  set c := PadicInt.toZModPow n (cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p])
  rw [← ZMod.natCast_zmod_val c, ← Nat.cast_one (R := ZMod (p ^ n)), ZMod.natCast_eq_natCast_iff]
  exact hmod.symm

/-- If `K` contains a primitive `p ^ n`-th root of unity, every value of the abelianized cyclotomic
character of `K` is a principal unit `≡ 1 mod p ^ n`. -/
theorem abelianizedLocalCyclotomicCharacter_mem_unitsPrincipal {n : ℕ}
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ n)) (g : Field.absoluteGaloisGroupAbelianization K) :
    abelianizedLocalCyclotomicCharacter p K g ∈ unitsPrincipal p n := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  rw [abelianizedLocalCyclotomicCharacter_mk]
  exact localCyclotomicCharacter_mem_unitsPrincipal hmu σ

end TauCeti
