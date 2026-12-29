import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Carries in a finite cyclic group

For the factor set of a cyclic extension (Tate, *Global class field theory*,
§9.6), use the least nonnegative index of each automorphism. The carry in
the addition of two indices is an integral cocycle.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open Finset

variable {G : Type*} [Group G]

/-- Number a finite cyclic group by powers of a chosen generator. -/
structure Numbering (G : Type*) [Group G] where
  gen : G
  index : G → ℕ
  lt : ∀ g, index g < orderOf gen
  pow : ∀ g, gen ^ index g = g

namespace Numbering

theorem exists_of_cyclic [Finite G] [IsCyclic G] : Nonempty (Numbering G) := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := G)
  have h (g : G) : ∃ i < orderOf s, s ^ i = g := by
    have hg := Finset.mem_univ g
    rw [← IsCyclic.image_range_orderOf hs, mem_image] at hg
    simpa only [mem_range] using hg
  choose f hf ht using h
  exact ⟨s, f, hf, ht⟩

variable (u : Numbering G)

theorem index_pow {i : ℕ} (hi : i < orderOf u.gen) : u.index (u.gen ^ i) = i :=
  pow_injOn_Iio_orderOf (u.lt _) hi (u.pow _)

/-- A carry occurs exactly when the sum reaches the group order. -/
noncomputable def carry (g h : G) : ℕ :=
  if u.index g + u.index h < orderOf u.gen then 0 else 1

theorem add_index (g h : G) :
    u.index g + u.index h = u.index (g * h) + u.carry g h * orderOf u.gen := by
  have he : u.gen ^ (u.index g + u.index h) = g * h := by rw [pow_add, u.pow, u.pow]
  rw [carry]
  split
  · rename_i hi
    rw [← he, u.index_pow hi, zero_mul, add_zero]
  · rename_i hi
    have hg := u.lt g
    have hh := u.lt h
    let i := u.index g + u.index h - orderOf u.gen
    have hi' : i < orderOf u.gen := by unfold i; omega
    have he' : u.gen ^ i = g * h := by
      rw [← he, show u.index g + u.index h = i + orderOf u.gen by unfold i; omega,
        pow_add, pow_orderOf_eq_one, mul_one]
    rw [← he', u.index_pow hi', one_mul]
    unfold i
    omega

theorem carry_add (g h k : G) :
    u.carry g h + u.carry (g * h) k = u.carry h k + u.carry g (h * k) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < orderOf u.gen from
    lt_of_le_of_lt (Nat.zero_le _) (u.lt g))
  have h₁ := u.add_index g h
  have h₂ := u.add_index (g * h) k
  have h₃ := u.add_index h k
  have h₄ := u.add_index g (h * k)
  rw [mul_assoc] at h₂
  rw [add_mul, add_mul]
  omega

theorem carry_gen [DecidableEq G] (h : 1 < orderOf u.gen) (g : G) :
    u.carry g u.gen = if g = u.gen⁻¹ then 1 else 0 := by
  classical
  have hg := u.lt g
  have h₁ : u.index u.gen = 1 := by simpa using u.index_pow h
  have hi : g = u.gen⁻¹ ↔ u.index g + 1 = orderOf u.gen := by
    rw [← mul_eq_one_iff_eq_inv]
    constructor
    · intro he
      have h₀ : u.index 1 = 0 := by
        simpa using u.index_pow (show 0 < orderOf u.gen by omega)
      have hm := u.add_index g u.gen
      rw [he, h₀, h₁, carry, h₁] at hm
      split at hm <;> simp only [zero_mul, one_mul] at hm <;> omega
    · intro he
      rw [← u.pow g, ← pow_succ, he, pow_orderOf_eq_one]
  rw [carry, h₁]
  simp only [hi]
  split <;> split <;> omega

end Numbering

end SectionConjecture.Standard.HasseNorm
