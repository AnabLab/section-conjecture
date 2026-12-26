/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RingTheory.IntegralDomain
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Euler's criterion for `n`-th powers in a finite field

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/FieldTheory/Finite/EulerCriterion.lean`.
Includes the cyclic group criterion from `TauCeti/GroupTheory/SpecificGroups/Cyclic/Basic.lean`
at the same commit.

Let `F` be a finite field with `q` elements and `n ∣ q - 1`. A nonzero `a ∈ F` is an `n`-th power
exactly when `a ^ ((q - 1) / n) = 1`. At `n = 2` this is Mathlib's `FiniteField.isSquare_iff`
(in odd characteristic).

## Main results

* `TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one`: Euler's criterion for
  `n`-th powers in a finite field.
-/

public section

/-- **Euler's criterion in a finite cyclic group.** If `n` divides the order of a finite cyclic
group `G`, then `x` is an `n`-th power exactly when `x ^ (Nat.card G / n) = 1`. -/
theorem IsCyclic.mem_range_powMonoidHom_iff {G : Type*} [CommGroup G] [IsCyclic G]
    [Finite G] {n : ℕ} (hn : n ∣ Nat.card G) (x : G) :
    x ∈ (powMonoidHom n : G →* G).range ↔ x ^ (Nat.card G / n) = 1 := by
  -- The `n`-th powers lie in the kernel of `y ↦ y ^ (Nat.card G / n)`, and both subgroups have
  -- `Nat.card G / n` elements.
  have hle : (powMonoidHom n : G →* G).range ≤ (powMonoidHom (Nat.card G / n) : G →* G).ker := by
    rintro _ ⟨y, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul,
      Nat.mul_div_cancel' hn, pow_card_eq_one']
  have hcard : Nat.card (powMonoidHom (Nat.card G / n) : G →* G).ker ≤
      Nat.card (powMonoidHom n : G →* G).range := by
    rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range,
      Nat.gcd_eq_right hn, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hn)]
  rw [Subgroup.eq_of_le_of_card_ge hle hcard, MonoidHom.mem_ker, powMonoidHom_apply]

namespace TauCeti.FiniteField

/-- **Euler's criterion in a finite field.** If `n ∣ #F - 1`, then a nonzero `a ∈ F` is an `n`-th
power exactly when `a ^ ((#F - 1) / n) = 1`. -/
theorem exists_pow_eq_iff_pow_card_sub_one_div_eq_one {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : n ∣ Nat.card F - 1) {a : F} (ha : a ≠ 0) :
    (∃ b, b ^ n = a) ↔ a ^ ((Nat.card F - 1) / n) = 1 := by
  have hcard : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units _
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := F)
    have := Nat.eq_zero_of_zero_dvd hn
    omega
  -- Euler's criterion in the cyclic group `Fˣ` of order `#F - 1`.
  have h := IsCyclic.mem_range_powMonoidHom_iff (hcard ▸ hn) (Units.mk0 _ ha)
  rw [hcard, ← Units.val_eq_one, Units.val_pow_eq_pow_val, Units.val_mk0] at h
  rw [← h]
  constructor
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact ha (by rw [← hb, zero_pow hn0])
    exact ⟨Units.mk0 b hb0, Units.ext (by simp [hb])⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, by simpa using congrArg Units.val hb⟩

end TauCeti.FiniteField
