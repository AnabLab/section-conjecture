/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Algebra automorphisms multiplying an element by a fixed factor

Ported from `TauCeti/Algebra/Algebra/Equiv.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`: the two lemmas on cancellable factors.

An automorphism `σ` multiplying an element `u` by a factor `c` that it fixes multiplies `u` by
`cᵏ` under its `k`-th power (`AlgEquiv.pow_apply_eq_mul_pow`), so when `u` is cancellable, the
order of `c` divides the order of `σ` (`AlgEquiv.orderOf_dvd_orderOf_of_apply_eq_mul`).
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

end AlgEquiv
