import SectionConjecture.LogBound.Kummer.PowerCost
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The index loss in Proposition 11.1 (`prop:kummer2`)

An element has a positive power in a subgroup of finite index, with
exponent at most the index. For elements congruent to one modulo four,
the odd part of that exponent is invertible on every finite level. This
gives the dyadic power needed for the first estimate in (11.4), even
for a subgroup that is not normal.
-/

namespace SectionConjecture.LogBound.Kummer.Square

noncomputable section

lemma odd_inverse {m : ℕ} (h : Odd m) (n : ℕ) :
    ∃ u r : ℕ, m * u = 1 + 2 ^ n * r := by
  obtain ⟨l, hl⟩ := h
  induction n with
  | zero => exact ⟨1, 2 * l, by rw [hl]; ring⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨1, l, by rw [hl]; ring⟩
    | succ n =>
      obtain ⟨u, r, hu⟩ := ih
      refine ⟨u * (m * u), r + 2 ^ n * r ^ 2, ?_⟩
      rw [← mul_assoc, hu]
      ring

lemma exponent {m t : ℕ} (hm : 0 < m) (ht : m ≤ 2 ^ t) (n : ℕ) :
    ∃ k a : ℕ, m * k = 2 ^ t + 2 ^ n * a := by
  obtain ⟨s, r, hr, he⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hs : s ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_of_dvd hm ⟨r, he⟩).trans ht
  obtain ⟨u, a, hu⟩ := odd_inverse hr n
  refine ⟨u * 2 ^ (t - s), 2 ^ t * a, ?_⟩
  rw [he]
  calc
    _ = 2 ^ (s + (t - s)) * (r * u) := by rw [pow_add]; ring
    _ = _ := by rw [Nat.add_sub_of_le hs, hu]; ring

variable {B : Type} [Ring B] {g : B}

/-- A congruence modulo 2^n persists under all positive powers. -/
lemma pow_near {n : ℕ} (h : ∃ X, g = 1 + (2 ^ n : ℕ) • X) (i : ℕ) :
    ∃ X, g ^ i = 1 + (2 ^ n : ℕ) • X := by
  obtain ⟨X, hx⟩ := h
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨Y, hy⟩ := ih
    refine ⟨X + Y * g, ?_⟩
    rw [pow_succ, hy, add_mul, one_mul, smul_mul_assoc, smul_add, ← add_assoc,
      ← hx]

lemma Near.dyadic (hg : Near g) (n : ℕ) :
    ∃ X, g ^ (2 ^ n : ℕ) = 1 + (2 ^ (n+1) : ℕ) • X := by
  induction n with
  | zero =>
    obtain ⟨X, hx⟩ := hg
    exact ⟨(2 : ℕ) • X, by rw [hx, pow_zero, pow_one, ← mul_smul]; rfl⟩
  | succ n ih =>
    obtain ⟨X, hx⟩ := ih
    refine ⟨X + (2 ^ n : ℕ) • (X * X), ?_⟩
    rw [pow_succ _ n, pow_mul, hx, pow_two, add_mul, one_mul, mul_add,
      mul_one, smul_mul_assoc, mul_smul_comm, ← mul_smul, smul_add,
      ← mul_smul, ← pow_add, ← pow_add]
    rw [show n + 1 + (n + 1) = n + 1 + 1 + n by omega, pow_succ _ (n+1),
      mul_comm _ 2, mul_smul, two_smul]
    abel


/-- All finite levels admit the same exponent t. The witnessing subgroup
element may depend on the level. -/
theorem Near.power_difference (hg : Near g) {m t : ℕ} (hm : 0 < m) (ht : m ≤ 2 ^ t)
    (n : ℕ) : ∃ k : ℕ, ∃ Z, (g ^ m) ^ k - g ^ (2 ^ t : ℕ) = (2 ^ n : ℕ) • Z := by
  obtain ⟨k, a, he⟩ := exponent hm ht n
  obtain ⟨Y, hy⟩ := pow_near
    (g := g ^ (2 ^ n : ℕ)) (n := n) (by
      obtain ⟨X, hx⟩ := hg.dyadic n
      exact ⟨(2 : ℕ) • X, by rw [hx, pow_succ _ n, mul_smul]⟩) a
  refine ⟨k, g ^ (2 ^ t : ℕ) * Y, ?_⟩
  rw [← pow_mul, he, pow_add, pow_mul, hy, mul_add, mul_one, add_sub_cancel_left,
    mul_smul_comm]

variable {G : Type} [Group G] {R V : Type} [CommRing R] [Nontrivial R]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- First half of (11.4) for one matrix, modulo an arbitrary 2-power.
The submodule can be the integral span of the smaller image plus
all matrices divisible by that power. -/
theorem index_cost (f : G →* Module.End R V) (H : Subgroup G)
    {t n : ℕ} (hpos : H.index ≠ 0) (ht : H.index ≤ 2 ^ t)
    (U : Submodule R (Module.End R V))
    (hn : ∀ Z, Cost U n Z) (hH : ∀ a ∈ H, f a ∈ U)
    (g : G) (hg : Near (f g)) :
    Cost U (t * (3 * Module.finrank R V)) (f g) := by
  have hh (k : ℕ) : (f g ^ (2 ^ t : ℕ)) ^ k ∈ U := by
    obtain ⟨m, hm, hm', hmem⟩ := H.exists_pow_mem_of_index_ne_zero hpos (g ^ k)
    obtain ⟨l, Z, he⟩ := (hg.pow k).power_difference hm (hm'.trans ht) n
    have hf := hH _ (H.pow_mem hmem l)
    simp only [map_pow] at hf
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact (U.sub_mem_iff_right hf).mp (he.symm ▸ (hn Z : (2 ^ n : ℕ) • Z ∈ U))
  simpa using cost_dyadic hn hg t hh 1

end
end SectionConjecture.LogBound.Kummer.Square
