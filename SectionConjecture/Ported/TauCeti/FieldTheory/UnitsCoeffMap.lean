/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.FieldTheory.GaloisCohomology.Coefficients
import TauCeti.FieldTheory.GaloisCohomology.Kummer

/-!
# Unit coefficients along an embedding of fields

Ported from `TauCeti/FieldTheory/GaloisCohomology/Units/CoeffMap.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`: the declarations absent from the pinned TauCeti, whose
`TauCeti/FieldTheory/GaloisCohomology/Kummer.lean` has `TauCeti.unitsCoeffMapSymm`.

For a `K`-embedding `σ : L →ₐ[K] Kˢ`, the chosen identification of separable closures
`separableClosureRingEquiv K L σ : Lˢ ≃+* Kˢ` carries the units of `Lˢ` to the units of `Kˢ` and
back. These are the coefficient legs, with unit coefficients, of corestriction and restriction
along `L/K`.

## Main definitions

* `TauCeti.unitsCoeffMap`: the units of `Kˢ` as units of `Lˢ`, inverse to
  `TauCeti.unitsCoeffMapSymm`.

## Main results

* `TauCeti.unitsCoeffMap_smul`: `unitsCoeffMap` is equivariant along `G_L ≃ₜ* Gal(Kˢ/σ(L))`.
* `TauCeti.unitsCoeffMapSymm_unitsCoeffMap`, `TauCeti.unitsCoeffMap_unitsCoeffMapSymm`: the two
  maps are inverse to each other, also as additive maps
  (`TauCeti.unitsCoeffMapSymm_comp_unitsCoeffMap`, `TauCeti.unitsCoeffMap_comp_unitsCoeffMapSymm`).
-/

noncomputable section

namespace TauCeti

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- **The units of `Kˢ` as units of `Lˢ`**, along the inverse of the identification of separable
closures: the inverse of `TauCeti.unitsCoeffMapSymm` (`unitsCoeffMapSymm_unitsCoeffMap`), and the
coefficient leg of restriction with unit coefficients, as `TauCeti.kummerCoeffMap` is for the
roots of unity. -/
def unitsCoeffMap : UnitsCoeff K →+ UnitsCoeff L :=
  MonoidHom.toAdditive (Units.map (separableClosureRingEquiv K L σ).symm.toMonoidHom)

/-- `unitsCoeffMap` applies the inverse identification of separable closures to a unit. -/
@[simp]
theorem toMul_unitsCoeffMap (x : UnitsCoeff K) :
    (unitsCoeffMap K L σ x).toMul =
      Units.map (separableClosureRingEquiv K L σ).symm.toMonoidHom x.toMul :=
  (rfl)

/-- **`unitsCoeffMap` is equivariant** along `G_L ≃ₜ* Gal(Kˢ/σ(L))`: an automorphism `g` of `Lˢ`
over `L` acts on `(Kˢ)ˣ` through its image in the subgroup of `G_K` fixing `σ(L)`. -/
@[simp]
theorem unitsCoeffMap_smul (g : AbsoluteGaloisGroup L) (x : UnitsCoeff K) :
    unitsCoeffMap K L σ (absoluteGaloisGroupEquivFixingSubgroup K L σ g • x) =
      g • unitsCoeffMap K L σ x := by
  refine Additive.toMul.injective ?_
  rw [Subgroup.smul_def (α := UnitsCoeff K), toMul_unitsCoeffMap, Additive.toMul_smul,
    Additive.toMul_smul, toMul_unitsCoeffMap]
  exact Units.ext (by simp [absoluteGaloisGroupEquivFixingSubgroup_apply])

/-- The two coefficient identifications of the units are inverse to each other. -/
@[simp]
theorem unitsCoeffMapSymm_unitsCoeffMap (x : UnitsCoeff K) :
    unitsCoeffMapSymm K L σ (unitsCoeffMap K L σ x) = x :=
  Additive.toMul.injective <| Units.ext <| by simp

/-- The two coefficient identifications of the units are inverse to each other. -/
@[simp]
theorem unitsCoeffMap_unitsCoeffMapSymm (y : UnitsCoeff L) :
    unitsCoeffMap K L σ (unitsCoeffMapSymm K L σ y) = y :=
  Additive.toMul.injective <| Units.ext <| by simp

/-- `TauCeti.unitsCoeffMapSymm_unitsCoeffMap` as an equality of additive maps. -/
@[simp]
theorem unitsCoeffMapSymm_comp_unitsCoeffMap :
    (unitsCoeffMapSymm K L σ).comp (unitsCoeffMap K L σ) = AddMonoidHom.id (UnitsCoeff K) :=
  AddMonoidHom.ext (unitsCoeffMapSymm_unitsCoeffMap K L σ)

/-- `TauCeti.unitsCoeffMap_unitsCoeffMapSymm` as an equality of additive maps. -/
@[simp]
theorem unitsCoeffMap_comp_unitsCoeffMapSymm :
    (unitsCoeffMap K L σ).comp (unitsCoeffMapSymm K L σ) = AddMonoidHom.id (UnitsCoeff L) :=
  AddMonoidHom.ext (unitsCoeffMap_unitsCoeffMapSymm K L σ)

end TauCeti
