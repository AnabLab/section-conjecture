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

## Main results

* `TauCeti.pow_eq_pow_of_modEq_of_pow_add_eq`: if `a ^ (i + q) = a ^ i`, then `a ^ m = a ^ n`
  whenever `m, n ≥ i` and `m ≡ n [MOD q]`.
* `TauCeti.pow_eq_pow_of_pow_succ_eq_pow`: if `a ^ (n + 1) = a ^ n` then `a ^ k = a ^ n` for all
  `k ≥ n`.
* `TauCeti.pow_pow_eq_self_of_pow_sq_eq_self`: if `a ^ (q ^ 2) = a` then `(a ^ q) ^ q = a`.
* `TauCeti.pow_pow_eq_self`: if `a ^ q = a`, then `a ^ q ^ k = a` for every `k : ℕ`.
* `TauCeti.pow_eq_self_of_pow_sub_one_eq_one`: if `n ≠ 0` and `a ^ (n - 1) = 1`, then `a ^ n = a`.
* `TauCeti.pow_eq_one_or_pow_eq_self_of_sq_eq_one`: if `x ^ 2 = 1`, every power of `x` is `1`
  or `x`.
* `TauCeti.pow_eq_self_of_sq_eq_one_of_odd`: if `x ^ 2 = 1`, every odd power of `x` is `x`.
* `TauCeti.mul_zpow_mul_mul_zpow`: in a commutative group, integer powers of monomials
  `a ^ i * b ^ j` multiply by adding their exponent vectors.
* `TauCeti.conj_zpow_eq_zpow_iff`: in a commutative group, `y * x ^ n * y⁻¹ = x ^ m` if and only if
  `x ^ (m - n) = 1`.
* `TauCeti.mul_pow_mul_eq_pow_succ_mul_pow`: in a commutative monoid, a natural power of a product
  times the first factor gives consecutive monomial exponents.
* `TauCeti.pow_mul_pow_eq_pow_of_pow_eq_one`: in a commutative monoid,
  `(ζ ^ j * z) ^ n = z ^ n` when `ζ ^ n = 1`.
* `TauCeti.zpow_sub_one_eq_one_of_zpow_eq_self`: if `a ^ n = a`, then `a ^ (n - 1) = 1`.
* `TauCeti.eq_mul_zpow_sub_iff_mul_zpow_eq`: in a group, `a = b * h ^ (n - m)` if and only if
  `a * h ^ m = b * h ^ n`.
* `TauCeti.zpow_sub_mul_zpow_sub_mul_zpow`: shifting an ordered integer-power product by an
  integer power of the right factor pulls the inverse power of the left factor outside.
* `TauCeti.zpow_neg_natCast_mul` and `TauCeti.neg_natCast_mul_zsmul`: in a division monoid,
  `x ^ (-(s * a)) = (x ^ (-a)) ^ s` for `s : ℕ` and `a : ℤ`.
* `TauCeti.pow_mul_mul_pow_mul_eq`: the carry of `Nat.add_eq_mod_add_carry`, read in the
  powers of an `n`-th root of `a`.
* `TauCeti.pow_two_pow_of_odd` and `TauCeti.nsmul_two_nsmul_of_odd`: for odd `n`, raising to the
  power `(n + 1) / 2` inverts squaring on elements killed by `n`.
* `TauCeti.directed_dvd_pow`: the powers of an element form a directed family for divisibility.
* `Function.Surjective.surjective_pow`: a surjective multiplicative map preserves surjectivity of
  the `n`-th power map.
* `Function.Bijective.bijective_pow_iff`: a bijective multiplicative map identifies bijectivity of
  the `n`-th power maps of its source and target.
* `IsUnit.isPeriodicPt_pow_iff`: a unit `x` is periodic of period `k` under `y ↦ y ^ q` (`0 < q`)
  if and only if `x ^ (q ^ k - 1) = 1`.

## Positive powers without identity

Without an identity there is no `x ^ 0`, so Mathlib's natural powers are unavailable; for example
a `NonUnitalRing` has none. `TauCeti.powSucc x n` is the product of `n + 1` copies of `x`, which
needs only a multiplication. In a monoid it is `x ^ (n + 1)` (`TauCeti.powSucc_eq_pow`), and
multiplicative maps preserve it (`TauCeti.map_powSucc`). In a semigroup positive powers add
their numbers of factors (`TauCeti.powSucc_add`).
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
