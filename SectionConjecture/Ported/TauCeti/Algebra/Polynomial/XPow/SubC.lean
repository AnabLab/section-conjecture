/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Roots, splitting and divisibility of `X ^ n - C a`

Ported from `TauCeti/Algebra/Polynomial/XPow/SubC.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

For `n ≠ 0`, membership in the root set of `X ^ n - C a` is the equation `x ^ n = a` in any
domain algebra; for `n = 0` the root set is empty. For `n = 2`, a single square root `δ` of `a`
splits the binomial over any commutative ring: its linear factors have roots `δ` and `-δ`. No
primitive root of unity is needed, so the splitting statement also applies in characteristic `2`.
Over an ordered field, `X ^ 2 + 1 = X ^ 2 - C (-1)` is irreducible since `-1` is not a square.
Over any nontrivial ring, the monic `X ^ n - C a` of degree `n` does not divide the geometric sum
`1 + X + ⋯ + X ^ (n - 1)`, which is monic of degree `n - 1`.

## Main results

* `Polynomial.mem_rootSet_X_pow_sub_C_iff_pow_eq`: root-set membership is an `n`-th power equation.
* `Polynomial.ne_zero_of_mem_rootSet_X_pow_sub_C_iff_pow_eq`: a root of `X ^ n - C a` forces `n ≠ 0`.
* `Polynomial.map_X_pow_sub_C_eq_X_sub_C_pow`: in exponential characteristic `p`, a `p`-th root
  `δ` of `a` makes `X ^ p - C a` the `p`-th power `(X - C δ) ^ p`.
* `Polynomial.irreducible_X_sq_add_one`: `X ^ 2 + 1` is irreducible over an ordered field.
* `Polynomial.not_X_pow_sub_C_dvd_geom_sum`: `X ^ n - C a` does not divide
  `1 + X + ⋯ + X ^ (n - 1)`.
-/


namespace Polynomial

universe u v

section RootSet

variable {F : Type u} [CommRing F] {E : Type v} [CommRing E] [IsDomain E]
  [Algebra F E] {a : F}

/-- An element of a domain algebra is a root of `X ^ n - C a` exactly when its `n`-th power
is `a`. -/
@[simp]
theorem mem_rootSet_X_pow_sub_C_iff_pow_eq {n : ℕ} (hn : n ≠ 0) {x : E} :
    x ∈ ((X : F[X]) ^ n - C a).rootSet E ↔ x ^ n = algebraMap F E a := by
  rw [(monic_X_pow_sub_C a hn).mem_rootSet, map_sub, aeval_X_pow, aeval_C,
    sub_eq_zero]

/-- A root of `X ^ n - C a` in a domain algebra forces `n ≠ 0`: for `n = 0` the binomial is the
constant `C (1 - a)`, whose root set is empty (`Polynomial.rootSet_C`, which covers the zero
polynomial by the convention `rootSet 0 = ∅`). -/
theorem ne_zero_of_mem_rootSet_X_pow_sub_C_iff_pow_eq {n : ℕ} {x : E}
    (hx : x ∈ ((X : F[X]) ^ n - C a).rootSet E) : n ≠ 0 := by
  rintro rfl
  rw [pow_zero, ← C_1, ← C_sub, rootSet_C] at hx
  exact Set.notMem_empty x hx

end RootSet

section Splits

variable {F : Type u} [CommRing F] {E : Type v} [CommRing E] [Algebra F E] {a : F} {δ : E}

/-- In exponential characteristic `p`, a `p`-th root `δ` of `a` in `E` makes `X ^ p - C a` a
`p`-th power there: its image in `E[X]` is `(X - C δ) ^ p`. -/
theorem map_X_pow_sub_C_eq_X_sub_C_pow (p : ℕ) [ExpChar E p] (hδ : δ ^ p = algebraMap F E a) :
    ((X : F[X]) ^ p - C a).map (algebraMap F E) = (X - C δ) ^ p := by
  rw [sub_pow_expChar, ← C_pow, hδ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]

end Splits

/-- **`X ^ 2 + 1` is irreducible over an ordered field**: a square is never `-1`. -/
theorem irreducible_X_sq_add_one (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : Irreducible (X ^ 2 + 1 : K[X]) := by
  have h := _root_.irreducible_X_pow_sub_C_of_prime Nat.prime_two (a := (-1 : K))
    fun b hb ↦ by nlinarith [sq_nonneg b]
  simpa [sub_eq_add_neg] using h

section GeomSum

variable {R : Type u} [Ring R] [Nontrivial R]

/-- For `n ≠ 0`, `X ^ n - C a` does not divide `1 + X + ⋯ + X ^ (n - 1)`, which is nonzero of
degree less than `n`. -/
theorem not_X_pow_sub_C_dvd_geom_sum (a : R) {n : ℕ} (hn : n ≠ 0) :
    ¬ (X ^ n - C a : R[X]) ∣ ∑ k ∈ Finset.range n, X ^ k := fun hdvd ↦ by
  have hdeg := (monic_X_pow_sub_C a hn).natDegree_le_of_dvd (monic_geom_sum_X hn).ne_zero hdvd
  have hle : (∑ k ∈ Finset.range n, X ^ k : R[X]).natDegree ≤ n - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦ by
      rw [natDegree_X_pow]
      have := Finset.mem_range.mp hk
      lia
  rw [natDegree_X_pow_sub_C] at hdeg
  lia

end GeomSum

end Polynomial
