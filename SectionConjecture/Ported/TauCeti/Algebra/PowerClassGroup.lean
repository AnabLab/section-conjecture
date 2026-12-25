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
`42c232351753f8efa24db70069ad189c0c6b22a0`: some of the declarations absent from the pinned
`TauCeti/Algebra/Group/PowerClassGroup.lean`, which has the definitions `TauCeti.powerSubgroup`,
`TauCeti.powerClassQuotient` and `TauCeti.powerClassHom`.

## Main results

* `TauCeti.powerClassQuotient_pow_eq_one`: `n` kills the power classes.
* `TauCeti.instSubsingletonPowerClassQuotientOne`: for `n = 1` the quotient is trivial.
* `TauCeti.instFiniteIndexPowerSubgroup`, `TauCeti.instIsFiniteRelIndexRangePowMonoidHom`,
  `MonoidHom.isFiniteRelIndex_comap_range_powMonoidHom`: finiteness of the index of `Gⁿ`, in `G`
  and relative to subgroups and preimages.
-/

namespace TauCeti

variable {G : Type*} [CommGroup G] (n : ℕ)

/-- **`n` kills the power classes**: every element of `G ⧸ Gⁿ` has `n`th power `1`. -/
@[simp]
theorem powerClassQuotient_pow_eq_one (x : powerClassQuotient G n) : x ^ n = 1 :=
  QuotientGroup.pow_eq_one_quotient_range_powMonoidHom n x

/-- For exponent one, every element represents the same power class. -/
instance instSubsingletonPowerClassQuotientOne : Subsingleton (powerClassQuotient G 1) :=
  subsingleton_of_forall_eq 1 fun x ↦ by
    simpa only [pow_one] using powerClassQuotient_pow_eq_one 1 x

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
