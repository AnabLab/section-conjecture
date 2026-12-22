import Mathlib

/-!
# The leading term of a translation difference (draft Prop 4.4, "Forcing exact order")

In characteristic `p`, with `q = p^{n-1}`, the draft computes
`(1 + (Y, Z))^{q h v} - 1 = ∑_j α_j(h) Z_j^q + (terms of degree ≥ 2q)`: "The variables on `L`
disappear since their `q`-th powers vanish."

We prove the algebraic identity behind this in any commutative ring of characteristic `p`.
For variables `z_j` with exponents `a_j ∈ ℕ`,
`∏_j (1 + z_j)^{q a_j} - 1 - ∑_j a_j z_j^q` lies in `J^2`, where `J = (z_j^q)_j`.
Variables with `z^q = 0` contribute the factor `1`.
-/

namespace SectionConjecture

variable {A : Type*} [CommRing A]

/-- `(1 + w)^u = 1 + u w + w^2 r`. -/
theorem one_add_pow_eq (w : A) (u : ℕ) : ∃ r, (1 + w) ^ u = 1 + u * w + w ^ 2 * r := by
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨u + r + w * r, by rw [pow_succ, hr]; push_cast; ring⟩

/-- In characteristic `p`, `(1 + z)^{p^m u} = 1 + u z^{p^m} + z^{2 p^m} r`. -/
theorem one_add_pow_char_pow_mul (p : ℕ) [Fact p.Prime] [CharP A p] (z : A) (m u : ℕ) :
    ∃ r, (1 + z) ^ (p ^ m * u) = 1 + u * z ^ p ^ m + z ^ (2 * p ^ m) * r := by
  obtain ⟨r, hr⟩ := one_add_pow_eq (z ^ p ^ m) u
  refine ⟨r, ?_⟩
  rw [pow_mul, add_pow_char_pow, one_pow, hr, ← pow_mul, mul_comm (p ^ m) 2]

/-- If `z^{p^m} = 0`, then `(1 + z)^{p^m u} = 1`: "the variables on `L` disappear". -/
theorem one_add_pow_char_pow_mul_of_pow_eq_zero (p : ℕ) [Fact p.Prime] [CharP A p] {z : A}
    {m : ℕ} (hz : z ^ p ^ m = 0) (u : ℕ) : (1 + z) ^ (p ^ m * u) = 1 := by
  rw [pow_mul, add_pow_char_pow, one_pow, hz, add_zero, one_pow]

/-- **Leading term of the translation difference.** In characteristic `p`,
`∏_j (1 + z_j)^{p^m a_j} - 1 - ∑_j a_j z_j^{p^m} ∈ J^2` with `J = (z_j^{p^m})_j`. -/
theorem prod_one_add_pow_sub_mem (p : ℕ) [Fact p.Prime] [CharP A p] {ι : Type*} (s : Finset ι)
    (z : ι → A) (a : ι → ℕ) (m : ℕ) :
    ∏ j ∈ s, (1 + z j) ^ (p ^ m * a j) - 1 - ∑ j ∈ s, (a j : A) * z j ^ p ^ m ∈
      Ideal.span (Set.range fun j => z j ^ p ^ m) ^ 2 := by
  classical
  set J := Ideal.span (Set.range fun j => z j ^ p ^ m)
  have hzJ : ∀ j, z j ^ p ^ m ∈ J := fun j => Ideal.subset_span ⟨j, rfl⟩
  -- each factor is `1 + w_j` with `w_j ∈ J` and `w_j - a_j z_j^q ∈ J^2`
  have hw : ∀ j, ∃ w, (1 + z j) ^ (p ^ m * a j) = 1 + w ∧ w ∈ J ∧
      w - a j * z j ^ p ^ m ∈ J ^ 2 := by
    intro j
    obtain ⟨r, hr⟩ := one_add_pow_char_pow_mul p (z j) m (a j)
    refine ⟨a j * z j ^ p ^ m + z j ^ (2 * p ^ m) * r, by rw [hr]; ring, ?_, ?_⟩
    · refine J.add_mem (J.mul_mem_left _ (hzJ j)) ?_
      rw [mul_comm 2, pow_mul]
      exact J.mul_mem_right _ (J.pow_mem_of_mem (hzJ j) 2 two_pos)
    · rw [add_sub_cancel_left, mul_comm 2, pow_mul, sq, sq]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (hzJ j) (hzJ j))
  choose w hw1 hwJ hw2 using hw
  simp_rw [hw1]
  -- `∏ (1 + w_j) - 1 - ∑ w_j ∈ J^2`, and `∏ (1 + w_j) - 1 ∈ J`
  have key : ∀ t : Finset ι, ∏ j ∈ t, (1 + w j) - 1 ∈ J ∧
      ∏ j ∈ t, (1 + w j) - 1 - ∑ j ∈ t, w j ∈ J ^ 2 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert b t hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb]
      obtain ⟨h1, h2⟩ := ih
      refine ⟨?_, ?_⟩
      · have : (1 + w b) * ∏ j ∈ t, (1 + w j) - 1 =
            w b + (∏ j ∈ t, (1 + w j) - 1) + w b * (∏ j ∈ t, (1 + w j) - 1) := by ring
        rw [this]
        exact J.add_mem (J.add_mem (hwJ b) h1) (J.mul_mem_left _ h1)
      · have : (1 + w b) * ∏ j ∈ t, (1 + w j) - 1 - (w b + ∑ j ∈ t, w j) =
            (∏ j ∈ t, (1 + w j) - 1 - ∑ j ∈ t, w j) + w b * (∏ j ∈ t, (1 + w j) - 1) := by ring
        rw [this, sq]
        exact Ideal.add_mem _ (by rwa [← sq]) (Ideal.mul_mem_mul (hwJ b) h1)
  have : ∏ j ∈ s, (1 + w j) - 1 - ∑ j ∈ s, (a j : A) * z j ^ p ^ m =
      (∏ j ∈ s, (1 + w j) - 1 - ∑ j ∈ s, w j) + ∑ j ∈ s, (w j - a j * z j ^ p ^ m) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [this]
  exact Ideal.add_mem _ (key s).2 (Ideal.sum_mem _ fun j _ => hw2 j)

end SectionConjecture

