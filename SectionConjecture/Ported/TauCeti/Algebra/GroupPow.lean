/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Order.Directed
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic.Group
import SectionConjecture.Ported.TauCeti.Algebra.NatCarry
import Mathlib.Data.Nat.Periodic
import Mathlib.Order.Filter.Defs

/-!
# Powers in monoids and groups

Ported from `TauCeti/Algebra/Group/Pow.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

Only `TauCeti.pow_mul_mul_pow_mul_eq` is ported: the carry of `Nat.add_eq_mod_add_carry`, read in
the powers of an `n`-th root of `a`.
-/

namespace TauCeti

variable {M : Type*} [Monoid M] {a : M} {q : ℕ}

/-- **Carries under scaling, in a monoid.** If `α ^ n = a` and `n = m d`, then for `p, q < d` the
product `α ^ (m p) * α ^ (m q)` is `α ^ ((m p + m q) % n)` times `a` when `p + q` carries
modulo `d`. -/
theorem pow_mul_mul_pow_mul_eq {α a : M} {n : ℕ} (hα : α ^ n = a) {m d p q : ℕ}
    (hmd : m * d = n) (hp : p < d) (hq : q < d) :
    α ^ (m * p) * α ^ (m * q) = α ^ ((m * p + m * q) % n) * if d ≤ p + q then a else 1 := by
  rw [← pow_add, Nat.add_eq_mod_add_carry hmd hp hq, pow_add, pow_mul, hα]
  split_ifs <;> simp

end TauCeti
