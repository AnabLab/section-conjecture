/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Data.Nat.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Carries in addition modulo a natural number

Ported from `TauCeti/Data/Nat/Carry.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`, without `Nat.mul_div_add_mul_div_add_carry`,
which is ported in `SectionConjecture/Ported/TauCeti/Brauer/BaseChange.lean`.

This file records identities for carries in addition modulo a natural number, under
reassociation and under multiplication between two moduli.

## Main results

* `Nat.add_div_eq_div_add_div_add_mod_add_mod_div`: the quotient of a sum is the sum of the
  quotients plus the carry `(i % q + j % q) / q` of the remainders.
* `Nat.carry_add_carry`: the two ways to associate a three-term sum produce the same total
  number of carries.
* `Nat.add_eq_mod_add_carry`: for `n = m d`, the carry of `m p + m q` modulo `n` is the carry of
  `p + q` modulo `d`.
-/

namespace Nat

/-- **The carry of a sum.** The quotient of `i + j` by `q` is the sum of the quotients of `i` and
`j` plus the carry `(i % q + j % q) / q` of their remainders. This holds for every `q`, including
`q = 0`. -/
theorem add_div_eq_div_add_div_add_mod_add_mod_div (i j q : ℕ) :
    (i + j) / q = i / q + j / q + (i % q + j % q) / q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [Nat.add_div hq, Nat.add_right_inj]
  split_ifs with h
  · exact (Nat.div_eq_of_lt_le (by simpa using h) (by
      simpa [two_mul] using Nat.add_lt_add (Nat.mod_lt i hq) (Nat.mod_lt j hq))).symm
  · exact (Nat.div_eq_of_lt (not_le.1 h)).symm

/-- The carries of `(i + j) + k` and of `i + (j + k)` modulo `n` agree: both count the
multiples of `n` in `i + j + k`. -/
theorem carry_add_carry {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    (if n ≤ (i + j) % n + k then 1 else 0) + (if n ≤ i + j then 1 else 0) =
      (if n ≤ j + k then 1 else 0) + (if n ≤ i + (j + k) % n then 1 else 0) := by
  simp only [add_mod_eq_ite, mod_eq_of_lt hi, mod_eq_of_lt hj, mod_eq_of_lt hk]
  split_ifs <;> omega

/-- **Carries under scaling.** For `n = m d` and `p, q < d`, the carry of
`m p + m q` modulo `n` is the carry of `p + q` modulo `d`. -/
theorem add_eq_mod_add_carry {m d n p q : ℕ} (hmd : m * d = n) (hp : p < d)
    (hq : q < d) :
    m * p + m * q = (m * p + m * q) % n + n * if d ≤ p + q then 1 else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : n = 0 := by simpa using hmd.symm
    simp
  have hlt : m * p + m * q < 2 * n := calc
    m * p + m * q = m * (p + q) := (mul_add _ _ _).symm
    _ < m * (2 * d) := Nat.mul_lt_mul_of_pos_left (by omega) hm
    _ = 2 * n := by rw [← hmd]; ring
  have hle (h : d ≤ p + q) : n ≤ m * p + m * q := calc
    n = m * d := hmd.symm
    _ ≤ m * (p + q) := Nat.mul_le_mul_left m h
    _ = m * p + m * q := mul_add _ _ _
  have hlt' (h : p + q < d) : m * p + m * q < n := calc
    m * p + m * q = m * (p + q) := (mul_add _ _ _).symm
    _ < m * d := Nat.mul_lt_mul_of_pos_left h hm
    _ = n := hmd
  generalize m * p + m * q = X at *
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod (hle h), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (hlt' (not_le.1 h))]
    omega

end Nat
