/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Reduction of the exponent of a cyclotomic automorphism

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RingTheory/RootsOfUnity/PrimitiveRoots.lean`.
The two formulas used for both the p-adic and archimedean calculations.
-/

public section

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
