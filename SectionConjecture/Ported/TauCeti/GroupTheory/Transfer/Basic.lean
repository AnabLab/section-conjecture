/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Transfer

/-!
# Transfer from right multiplication of representatives

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/GroupTheory/Transfer/Basic.lean`.
Only the product for a normal subgroup is needed beyond the pinned transfer results.
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*} [CommGroup A]
variable (ϕ : H →* A)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- For a normal finite-index subgroup, the transfer may be computed by multiplying on the
right of quotient representatives. This convention makes the transfer of a representative the
product of the corresponding factor-set values. -/
theorem transfer_eq_prod_mul_out [H.Normal] [H.FiniteIndex] (g : G) :
    transfer ϕ g = ∏ q : G ⧸ H,
      ϕ ⟨q.out * g * (q * (g : G ⧸ H)).out⁻¹, by
        apply (QuotientGroup.eq_one_iff _).mp
        simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩ := by
  have hf : Function.Bijective fun q : G ⧸ H => (q.out⁻¹ : G ⧸ H) := by
    simpa using (Equiv.inv (G ⧸ H)).bijective
  have hπ : ∀ q : G ⧸ H,
      (((q * (g : G ⧸ H)⁻¹).out⁻¹ : G) : G ⧸ H) = (g * q.out⁻¹ : G) := by
    intro q
    simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  -- Use the inverse representatives as a left transversal, then reindex by right multiplication.
  rw [transfer_eq_prod_of_bijective ϕ (fun q : G ⧸ H => q.out⁻¹) hf g
    (fun q => q * (g : G ⧸ H)⁻¹) hπ]
  refine (Fintype.prod_equiv (Equiv.mulRight (g : G ⧸ H)) _ _ ?_).symm
  intro q
  congr 1
  apply Subtype.ext
  simp [mul_assoc]

end MonoidHom
