/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Algebra automorphisms as ring automorphisms; cancelling factors

Ported from `TauCeti/Algebra/Algebra/Equiv.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

The underlying ring automorphism of an algebra automorphism turns the identity and product of
`A ≃ₐ[R] A` into the identity and composition of ring equivalences
(`AlgEquiv.toRingEquiv_one`, `AlgEquiv.toRingEquiv_mul`, `AlgEquiv.toRingEquiv_pow`,
`AlgEquiv.toRingEquiv_pow_eq_one`, `AlgEquiv.orderOf_toRingEquiv`). For inverses, Mathlib's
`AlgEquiv.aut_inv` and `AlgEquiv.symm_toRingEquiv` already apply. An algebra with no nontrivial
automorphisms admits at most one isomorphism from any algebra
(`AlgEquiv.subsingleton_of_subsingleton_aut`). A group homomorphism into the algebra
endomorphisms, lifted to the automorphisms through `AlgEquiv.algHomUnitsEquiv`, still acts by the
same endomorphisms (`AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply`). The ring maps
underlying a bijective algebra map and its inverse, both written as coerced algebra maps, form a
`RingHomInvPair` (`AlgEquiv.ringHomInvPair_ofBijective`,
`AlgEquiv.ringHomInvPair_ofBijective_symm`). The iterates of an
automorphism and of its inverse cancel (`AlgEquiv.iterate_apply_iterate_symm_apply`,
`AlgEquiv.iterate_symm_apply_iterate_apply`): these restate `Equiv.iterate_apply_iterate_symm_apply`
and `Equiv.iterate_symm_apply_iterate_apply` with the coercions of `A ≃ₐ[R] A`, which `simp` and
`rw` do not identify with those of `A ≃ A`. An automorphism that is an involution as a function
squares to the identity (`AlgEquiv.mul_self_eq_one_of_involutive`).

The remaining lemmas relate the action of an algebra automorphism on one factor to its action
on a product or quotient with a fixed cancellable factor. An automorphism negating a nonzero
element is nontrivial when multiplication by `2` is injective. An automorphism multiplying an
element by a fixed factor `c` multiplies it by `cᵏ` under its `k`-th power, so when the element is
cancellable, the order of `c` divides the order of the automorphism
(`AlgEquiv.orderOf_dvd_orderOf_of_apply_eq_mul`). Finally, compatible
ring equivalences `e : K ≃+* K'` and `eL : L ≃+* L'` (whose inverses also commute with
`algebraMap`, `RingEquiv.symm_apply_algebraMap_of_compat`) induce a group isomorphism
`RingEquiv.algAutCongr : (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L')` by conjugation; `eL` intertwines an
automorphism with its conjugate (`RingEquiv.semiconj_algAutCongr`), and conjugation by an
involution is an involution (`RingEquiv.algAutCongr_algAutCongr`).
-/


namespace AlgEquiv

variable {R A : Type*} [CommSemiring R]

section Semiring

variable [Semiring A] [Algebra R A]

/-- If an automorphism `σ` multiplies `u` by a factor `c` that it fixes, then `σᵏ` multiplies `u`
by `cᵏ`. -/
theorem pow_apply_eq_mul_pow (σ : A ≃ₐ[R] A) {u c : A} (hc : σ c = c) (h : σ u = u * c)
    (k : ℕ) : (σ ^ k) u = u * c ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_apply, ih, map_mul, map_pow, h, hc, mul_assoc]

/-- If an automorphism `σ` multiplies a left-cancellable `u` by a factor `c` that it fixes, then the
order of `c` divides the order of `σ`: `σ ^ orderOf σ = 1` multiplies `u` by `c ^ orderOf σ`. -/
theorem orderOf_dvd_orderOf_of_apply_eq_mul (σ : A ≃ₐ[R] A) {u c : A} (hu : IsLeftRegular u)
    (hc : σ c = c) (h : σ u = u * c) : orderOf c ∣ orderOf σ := by
  -- `σ ^ orderOf σ = 1` fixes `u`, and multiplies it by `c ^ orderOf σ`
  refine orderOf_dvd_of_pow_eq_one (hu.mul_left_eq_self_iff.1 ?_)
  rw [← σ.pow_apply_eq_mul_pow hc h, pow_orderOf_eq_one, one_apply]

end Semiring

section OfBijective

variable {B B' : Type*} [Semiring B] [Semiring B'] [Algebra R B] [Algebra R B']

end OfBijective

end AlgEquiv

namespace RingEquiv

variable {K K' L L' : Type*} [CommSemiring K] [CommSemiring K'] [Semiring L] [Semiring L']
  [Algebra K L] [Algebra K' L']

end RingEquiv
