/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.Algebra.Group.PowerClassGroup
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom

/-!
# The group of `n`th power classes `G ⧸ Gⁿ`

Ported from `TauCeti/Algebra/Group/PowerClassGroup/Basic.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`: the declarations absent from the pinned
`TauCeti/Algebra/Group/PowerClassGroup.lean`, which has the definitions.

For a commutative group `G` the subgroup `Gⁿ` of `n`th powers is the range of `powMonoidHom n`,
and this file names it together with the quotient `G ⧸ Gⁿ` and the class of an element. At `n = 2`
the subgroup is Mathlib's `Subgroup.square G`, by `TauCeti.square_eq_range_powMonoidHom`.

## Main definitions

* `TauCeti.powerSubgroup`: the subgroup `Gⁿ ≤ G`, whose elements are characterised as the `n`th
  powers by `TauCeti.mem_powerSubgroup_iff`, and which is the range of `powMonoidHom n` by
  `TauCeti.powerSubgroup_eq_range_powMonoidHom`.
* `TauCeti.powerClassQuotient`, `TauCeti.powerClassHom`: the quotient `G ⧸ Gⁿ` and the map taking
  an element to its power class. It is surjective (`TauCeti.powerClassHom_surjective`) with kernel
  `Gⁿ` (`TauCeti.ker_powerClassHom`), so it presents `G ⧸ Gⁿ` as the quotient of `G` by the `n`th
  powers. For `n = 1` the quotient is trivial.
* `Units.powerClassHom_eq_one_iff_exists_pow` tests triviality of a unit's power class by taking
  roots in the underlying monoid.
* `Subgroup.powerSubgroup_index_le`: a subgroup of index `m` contains `Gᵐ`.
* `TauCeti.powerClassMap`: the map `G ⧸ Gⁿ → H ⧸ Hⁿ` induced by a homomorphism `G →* H`, which
  carries `n`th powers to `n`th powers. It is functorial (`TauCeti.powerClassMap_id`,
  `TauCeti.powerClassMap_comp`); for a field extension `L/K` and `f` the map `Kˣ →* Lˣ` it is the
  map of power classes along which Kummer theory is natural in the field.
-/

namespace TauCeti

variable {G : Type*} [CommGroup G] (n : ℕ)

/-- A unit has trivial power class exactly when its value has a `k`th root in the
underlying monoid. This includes `k = 0`, when both sides say that the unit is one. -/
theorem _root_.Units.powerClassHom_eq_one_iff_exists_pow {M : Type*} [CommMonoid M] {k : ℕ}
    (u : Mˣ) :
    powerClassHom Mˣ k u = 1 ↔ ∃ z : M, z ^ k = u := by
  rw [← MonoidHom.mem_ker, ker_powerClassHom, powerSubgroup_eq_range_powMonoidHom,
    ← QuotientGroup.eq_one_iff, powMonoidHom_range_mk_eq_one_iff_exists_pow]

/-- **`n` kills the power classes**: every element of `G ⧸ Gⁿ` has `n`th power `1`. -/
@[simp]
theorem powerClassQuotient_pow_eq_one (x : powerClassQuotient G n) : x ^ n = 1 :=
  QuotientGroup.pow_eq_one_quotient_range_powMonoidHom n x

/-- For exponent one, every element represents the same power class. -/
instance instSubsingletonPowerClassQuotientOne : Subsingleton (powerClassQuotient G 1) :=
  subsingleton_of_forall_eq 1 fun x ↦ by
    simpa only [pow_one] using powerClassQuotient_pow_eq_one 1 x

/-- **A subgroup contains the powers to the exponent of its index**: `(G ⧸ H)` has order
`[G : H]`, so `g ^ [G : H] ∈ H` for every `g`. When `H` has infinite index the exponent is `0`
and the statement is trivial. -/
theorem _root_.Subgroup.powerSubgroup_index_le (H : Subgroup G) :
    powerSubgroup G H.index ≤ H := fun _ hx ↦ by
  obtain ⟨g, rfl⟩ := (mem_powerSubgroup_iff _).1 hx
  exact H.pow_index_mem g

/-! ### Functoriality -/

variable {H : Type*} [CommGroup H]

/-- When `Gⁿ` (as the range of `powMonoidHom n`) has finite index in `G`, `powerSubgroup G n` has
finite index in `G`, so the quotient `powerClassQuotient G n` is finite. -/
instance instFiniteIndexPowerSubgroup {G : Type*} [CommGroup G] {n : ℕ}
    [(powMonoidHom n : G →* G).range.FiniteIndex] :
    (powerSubgroup G n).FiniteIndex :=
  powerSubgroup_eq_range_powMonoidHom G n ▸ inferInstance

/-- When `Gⁿ` has finite index in `G`, it has finite relative index in every subgroup `Δ` of `G`
(equivalently, `Δ` has finite index over `Δ ∩ Gⁿ`). -/
instance instIsFiniteRelIndexRangePowMonoidHom {G : Type*} [CommGroup G] {n : ℕ}
    [(powMonoidHom n : G →* G).range.FiniteIndex] (Δ : Subgroup G) :
    (powMonoidHom n : G →* G).range.IsFiniteRelIndex Δ :=
  Subgroup.isFiniteRelIndex_of_finiteIndex

/-- A subgroup `Δ` of `G` meeting `Gⁿ` in a subgroup of finite index also meets the preimage of
`Hⁿ` under a homomorphism `f : G →* H` in a subgroup of finite index. -/
instance _root_.MonoidHom.isFiniteRelIndex_comap_range_powMonoidHom {G H : Type*} [CommGroup G]
    [CommGroup H] (f : G →* H) (n : ℕ) (Δ : Subgroup G)
    [(powMonoidHom n : G →* G).range.IsFiniteRelIndex Δ] :
    ((powMonoidHom n : H →* H).range.comap f).IsFiniteRelIndex Δ := by
  let : (powerSubgroup G n).IsFiniteRelIndex Δ := by
    simpa only [powerSubgroup] using
      (inferInstance : (powMonoidHom n : G →* G).range.IsFiniteRelIndex Δ)
  exact Subgroup.isFiniteRelIndex_of_le_left Δ (powerSubgroup_le_comap n f)

end TauCeti
