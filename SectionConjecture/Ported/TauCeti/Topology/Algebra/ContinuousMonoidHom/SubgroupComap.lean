/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Restriction of a continuous homomorphism to a subgroup preimage

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/Topology/Algebra/ContinuousMonoidHom/Basic.lean`.
Only the restriction and its application lemmas.
-/

public section

namespace ContinuousMonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The restriction of a continuous homomorphism `f : H → G` to the preimage of a subgroup `U`,
both carrying the subspace topology, as a continuous homomorphism `f⁻¹(U) → U`: the continuous
form of `MonoidHom.subgroupComap`. -/
def subgroupComap {H : Type*} [Group H] [TopologicalSpace H] (f : H →ₜ* G)
    (U : Subgroup G) : U.comap (f : H →* G) →ₜ* U where
  toMonoidHom := (f : H →* G).subgroupComap U
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_subgroupComap {H : Type*} [Group H] [TopologicalSpace H] (f : H →ₜ* G)
    (U : Subgroup G) :
    (f.subgroupComap U : U.comap (f : H →* G) →* U) = (f : H →* G).subgroupComap U :=
  (rfl)

@[simp]
theorem subgroupComap_apply_coe {H : Type*} [Group H] [TopologicalSpace H] (f : H →ₜ* G)
    (U : Subgroup G) (x : U.comap (f : H →* G)) : (f.subgroupComap U x : G) = f x :=
  (rfl)

/-- An element of `f⁻¹(U)` acts through `f.subgroupComap U` as its image under `f`. -/
theorem subgroupComap_smul {H : Type*} [Group H] [TopologicalSpace H] (f : H →ₜ* G)
    (U : Subgroup G) {α : Type*} [SMul G α] (x : U.comap (f : H →* G)) (a : α) :
    f.subgroupComap U x • a = f x • a :=
  (rfl)

end ContinuousMonoidHom
