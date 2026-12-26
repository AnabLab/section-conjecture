/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Base change of algebra automorphisms

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/Algebra/TensorProduct/BaseChange.lean`.
Only the action on the second tensor factor and its formula on pure tensors are included.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

section AutHom

variable {K : Type*} [CommSemiring K] (A L : Type*) [CommSemiring A] [Algebra K A] [Semiring L]
  [Algebra K L]

/-- The base change `σ ↦ id ⊗ σ` of automorphisms of `L` along a commutative `K`-algebra `A`,
as a homomorphism into the `A`-algebra automorphisms of `A ⊗[K] L`. This is the analogue for
automorphism groups of Mathlib's `Module.End.baseChangeHom`. -/
noncomputable def baseChangeAutHom : (L ≃ₐ[K] L) →* (A ⊗[K] L ≃ₐ[A] A ⊗[K] L) where
  toFun σ := Algebra.TensorProduct.congr AlgEquiv.refl σ
  map_one' := Algebra.TensorProduct.congr_refl
  map_mul' _ _ := AlgEquiv.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)

variable {A L}

/-- The base change of an automorphism on a pure tensor. -/
@[simp]
theorem baseChangeAutHom_tmul (σ : L ≃ₐ[K] L) (a : A) (x : L) :
    baseChangeAutHom A L σ (a ⊗ₜ x) = a ⊗ₜ σ x :=
  (rfl)

end AutHom

end Algebra.TensorProduct
