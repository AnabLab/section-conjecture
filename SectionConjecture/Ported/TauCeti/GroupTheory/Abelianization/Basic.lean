/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Abelianization and conjugation for transfer

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/GroupTheory/Abelianization/Basic.lean`.
Uses the pinned namespace `Abelianization`. Omits the product and element lifting results.
-/

public section

namespace Abelianization

variable {G : Type*} [Group G]

/-- Conjugate elements have the same image in the abelianization. -/
@[simp]
lemma of_inv_mul_mul (p q : G) : of (p⁻¹ * q * p) = of q := by
  simp only [map_mul, map_inv, inv_mul_cancel_comm]

/-- An element has trivial image in the abelianization exactly when it is in the commutator
subgroup. -/
@[simp]
theorem of_eq_one_iff {g : G} : of g = 1 ↔ g ∈ commutator G := by
  rw [← MonoidHom.mem_ker, ker_of]

/-- The abelianization map of a commutative group is injective. -/
theorem of_injective [IsMulCommutative G] : Function.Injective (of (G := G)) :=
  (MonoidHom.ker_eq_bot_iff _).1 (by rw [ker_of, commutator_eq_bot])

/-- Two isomorphisms out of an abelianization agree if they agree on the classes of elements. -/
theorem mulEquiv_ext {M : Type*} [Monoid M] {e e' : Abelianization G ≃* M}
    (h : ∀ x : G, e (of x) = e' (of x)) : e = e' :=
  MulEquiv.toMonoidHom_injective (hom_ext _ _ (MonoidHom.ext h))

end Abelianization
