import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# The scalar exponent in (11.4) (`eq:matrix`)

For b ≥ 2 the unit 1 + 2^b generates the principal units of depth b
at every finite level. If the image subgroup has index at most 2^t,
a power with exponent at most 2^t lies in that subgroup. Its powers
realize 1 + 2^(b+t) modulo every prescribed power of two.
-/

namespace SectionConjecture.LogBound.Kummer.Units

variable {b c t m : ℕ}

lemma dyadic_step (hb : 2 ≤ b) (hc : Odd c) :
    ∃ d : ℕ, Odd d ∧ (1 + 2 ^ b * c) ^ 2 = 1 + 2 ^ (b + 1) * d := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hb
  have he := (even_two.pow_of_ne_zero (by omega : 1 + a ≠ 0)).mul_right (c ^ 2)
  refine ⟨c + 2 ^ (1 + a) * c ^ 2, hc.add_even he, ?_⟩
  rw [pow_add 2 2 a, pow_succ, pow_add 2 1 a]
  ring

lemma dyadic (hb : 2 ≤ b) (hc : Odd c) (n : ℕ) :
    ∃ d : ℕ, Odd d ∧ (1 + 2 ^ b * c) ^ (2 ^ n : ℕ) = 1 + 2 ^ (b + n) * d := by
  induction n with
  | zero => exact ⟨c, hc, by simp⟩
  | succ n ih =>
    obtain ⟨d, hd, he⟩ := ih
    rw [pow_succ 2 n, pow_mul, he]
    exact dyadic_step (by omega : 2 ≤ b + n) hd

lemma odd_exp (hb : 2 ≤ b) (hc : Odd c) (hm : Odd m) :
    ∃ d : ℕ, Odd d ∧ (1 + 2 ^ b * c) ^ m = 1 + 2 ^ b * d := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨e, _, he⟩ := dyadic_step hb hc
  induction k with
  | zero => exact ⟨c, hc, by simp⟩
  | succ k ih =>
    obtain ⟨d, hd, h⟩ := ih
    refine ⟨d + 2 * ((1 + 2 ^ b * d) * e), hd.add_even (even_two.mul_right _), ?_⟩
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, he, h, pow_succ]
    ring

lemma lift (hb : 2 ≤ b) (hc : Odd c) (n : ℕ) :
    ∃ j k : ℕ, (1 + 2 ^ b * c) ^ j = 1 + 2 ^ b + 2 ^ (b + n) * k := by
  have ho : Odd (1 + 2 ^ b * c) :=
    odd_one.add_even ((even_two.pow_of_ne_zero (by omega : b ≠ 0)).mul_right c)
  induction n with
  | zero =>
    obtain ⟨k, rfl⟩ := hc
    exact ⟨1, 2 * k, by simp; ring⟩
  | succ n ih =>
    obtain ⟨j, k, he⟩ := ih
    rcases Nat.even_or_odd k with hk | hk
    · obtain ⟨l, rfl⟩ := hk
      exact ⟨j, l, by rw [he, ← add_assoc b n, pow_succ]; ring⟩
    · obtain ⟨d, hd, h⟩ := dyadic hb hc n
      have hu : Odd ((1 + 2 ^ b * c) ^ j) := ho.pow
      obtain ⟨l, hl⟩ := hk.add_odd (hu.mul hd)
      refine ⟨j + 2 ^ n, l, ?_⟩
      rw [pow_add, h, ← add_assoc b n, pow_succ]
      calc
        _ = (1 + 2 ^ b * c) ^ j + 2 ^ (b+n) * ((1 + 2 ^ b * c) ^ j * d) := by ring
        _ = 1 + 2 ^ b + 2 ^ (b+n) * (k + (1 + 2 ^ b * c) ^ j * d) := by rw [he]; ring
        _ = _ := by rw [hl]; ring

theorem scalar_power (hb : 2 ≤ b) (hm : 0 < m) (ht : m ≤ 2 ^ t) (l : ℕ) :
    ∃ j k : ℕ, ((1 + 2 ^ b) ^ m) ^ j = 1 + 2 ^ (b + t) + 2 ^ l * k := by
  obtain ⟨s, r, hr, he⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hs : s ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_of_dvd hm ⟨r, he⟩).trans ht)
  obtain ⟨d, hd, hu⟩ := dyadic hb (show Odd (1 : ℕ) from odd_one) t
  rw [mul_one] at hu
  obtain ⟨c, hc, hw⟩ := odd_exp (by omega : 2 ≤ b + t) hd hr
  obtain ⟨j, k, hj⟩ := lift (by omega : 2 ≤ b + t) hc l
  have hmt : m * 2 ^ (t - s) = 2 ^ t * r := by
    rw [he, mul_right_comm, ← pow_add, Nat.add_sub_of_le hs]
  refine ⟨2 ^ (t - s) * j, 2 ^ (b + t) * k, ?_⟩
  rw [pow_mul _ (2 ^ (t - s)) j, ← pow_mul _ m, hmt, pow_mul _ (2 ^ t), hu, hw, hj,
    pow_add]
  ring

end SectionConjecture.LogBound.Kummer.Units
