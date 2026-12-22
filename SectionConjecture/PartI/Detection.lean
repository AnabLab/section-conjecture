import Mathlib

/-!
# The detection step of draft Prop 4.4 (`prop:splitrank`)

The draft pushes a nonzero series in variables `X_0, …, X_{N-1}` to one variable by
substituting `X^{p^{um}}` for `X_u`: "A nonzero series stays nonzero for all sufficiently large
`m`: order exponent vectors lexicographically from the last variable, and use the least vector in
the support. At the first differing position an increase of one costs more than all lower
positions of that fixed least vector together. Thus its term cannot cancel."

With `P = p^m`, the exponent vector `μ` goes to `X^{w_P(μ)}` with `w_P(μ) = ∑_u μ_u P^u`. We
prove that for the colex-least `ν` in the support, no other `μ` in the support has
`w_P(μ) = w_P(ν)` once `P > ∑_u ν_u`. Hence the coefficient of `X^{w_P(ν)}` after substitution is
the coefficient of `ν`.
-/

namespace SectionConjecture

open Finset

variable {N : ℕ}

/-- The weight `w_P(μ) = ∑_u μ_u P^u`, the exponent of `X` after `X_u ↦ X^{P^u}`. -/
def substWeight (P : ℕ) (μ : Fin N → ℕ) : ℕ := ∑ u, μ u * P ^ (u : ℕ)

private theorem sum_split (i : Fin N) (g : Fin N → ℕ) :
    ∑ u, g u = ∑ u ∈ univ.filter (· < i), g u + (g i + ∑ u ∈ univ.filter (i < ·), g u) := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (· < i)]
  congr 1
  have : univ.filter (fun u => ¬ u < i) = insert i (univ.filter (i < ·)) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt]
    constructor
    · intro h; rcases h.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact h.ge
      · exact h.le
  rw [this, sum_insert (by simp)]

/-- If `ν` is colex-below `μ` (they agree above position `i`, and `ν_i < μ_i`) and
`P > ∑_u ν_u`, then `w_P(ν) < w_P(μ)`. -/
theorem substWeight_lt {P : ℕ} {ν μ : Fin N → ℕ} (hP : ∑ u, ν u < P) (i : Fin N)
    (habove : ∀ j, i < j → ν j = μ j) (hi : ν i < μ i) :
    substWeight P ν < substWeight P μ := by
  have hP1 : 1 ≤ P := by omega
  have hPi : 0 < P ^ (i : ℕ) := pow_pos (by omega) _
  rw [substWeight, substWeight, sum_split i, sum_split i]
  have hC : ∑ u ∈ univ.filter (i < ·), ν u * P ^ (u : ℕ) =
      ∑ u ∈ univ.filter (i < ·), μ u * P ^ (u : ℕ) :=
    sum_congr rfl fun u hu => by rw [habove u (mem_filter.mp hu).2]
  -- the lower part of `ν` is less than `P^i`
  have hA : ∑ u ∈ univ.filter (· < i), ν u * P ^ (u : ℕ) < P ^ (i : ℕ) := by
    have h1 : (∑ u ∈ univ.filter (· < i), ν u * P ^ (u : ℕ)) * P ≤
        (∑ u, ν u) * P ^ (i : ℕ) := by
      rw [sum_mul, sum_mul]
      calc ∑ u ∈ univ.filter (· < i), ν u * P ^ (u : ℕ) * P
          ≤ ∑ u ∈ univ.filter (· < i), ν u * P ^ (i : ℕ) := by
            refine sum_le_sum fun u hu => ?_
            rw [mul_assoc, ← pow_succ]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (mem_filter.mp hu).2)
        _ ≤ ∑ u, ν u * P ^ (i : ℕ) := sum_le_sum_of_subset (filter_subset _ _)
    have h2 : (∑ u, ν u) * P ^ (i : ℕ) < P * P ^ (i : ℕ) := Nat.mul_lt_mul_of_pos_right hP hPi
    have h3 : (∑ u ∈ univ.filter (· < i), ν u * P ^ (u : ℕ)) * P < P ^ (i : ℕ) * P := by
      rw [mul_comm (P ^ (i : ℕ))]; omega
    exact Nat.lt_of_mul_lt_mul_right h3
  have hmi : (ν i + 1) * P ^ (i : ℕ) ≤ μ i * P ^ (i : ℕ) := Nat.mul_le_mul_right _ hi
  rw [add_mul, one_mul] at hmi
  rw [hC]
  generalize ∑ u ∈ univ.filter (· < i), ν u * P ^ (u : ℕ) = a at hA ⊢
  generalize ∑ u ∈ univ.filter (· < i), μ u * P ^ (u : ℕ) = b
  generalize ∑ u ∈ univ.filter (i < ·), μ u * P ^ (u : ℕ) = c
  generalize ν i * P ^ (i : ℕ) = x at hmi ⊢
  generalize μ i * P ^ (i : ℕ) = y at hmi ⊢
  generalize P ^ (i : ℕ) = z at hA hmi
  omega

/-- **Detection step.** For any nonzero coefficient function `f` on exponent vectors, take the
colex-least `ν` in its support. Once `P > ∑_u ν_u`, no other exponent vector in the support has
the same weight as `ν`. -/
theorem exists_unique_substWeight {k : Type*} [Zero k] (f : (Fin N → ℕ) → k) (hf : f ≠ 0) :
    ∃ ν, f ν ≠ 0 ∧ ∀ P, ∑ u, ν u < P →
      ∀ μ, f μ ≠ 0 → substWeight P μ = substWeight P ν → μ = ν := by
  -- colex order: lexicographic in the reversed index order
  let key : (Fin N → ℕ) → Lex ((Fin N)ᵒᵈ → ℕ) := fun μ => toLex fun u => μ (OrderDual.ofDual u)
  have hkey : Function.Injective key := by
    intro μ μ' h
    funext u
    exact congrFun (toLex.injective h) (OrderDual.toDual u)
  have hwf : WellFounded (InvImage (· < ·) key) := InvImage.wf key wellFounded_lt
  obtain ⟨ν, hν, hmin⟩ := hwf.has_min {μ | f μ ≠ 0}
    (by by_contra h; exact hf (funext fun μ => by
      by_contra h'; exact h ⟨μ, h'⟩))
  refine ⟨ν, hν, fun P hP μ hμ hw => ?_⟩
  by_contra hne
  have hlt : key ν < key μ := by
    rcases lt_trichotomy (key ν) (key μ) with h | h | h
    · exact h
    · exact absurd (hkey h).symm hne
    · exact absurd h (hmin μ hμ)
  obtain ⟨i, hi1, hi2⟩ := hlt
  have := substWeight_lt (ν := ν) (μ := μ) hP (OrderDual.ofDual i)
    (fun j hj => hi1 (OrderDual.toDual j) hj) hi2
  omega

/-- The exponent vectors of a given weight form a finite set (for `P ≥ 1`). -/
def substFiber (P n : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ => range (n + 1)).filter (substWeight P · = n)

theorem mem_substFiber {P n : ℕ} (hP : 1 ≤ P) {μ : Fin N → ℕ} :
    μ ∈ substFiber P n ↔ substWeight P μ = n := by
  simp only [substFiber, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h u
  have : μ u * P ^ (u : ℕ) ≤ substWeight P μ :=
    single_le_sum (f := fun u => μ u * P ^ (u : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ u)
  have : μ u ≤ μ u * P ^ (u : ℕ) := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  omega

/-- **The term cannot cancel.** After `X_u ↦ X^{P^u}`, the coefficient of `X^{w_P(ν)}` is
`∑_{w_P(μ) = w_P(ν)} f(μ) = f(ν) ≠ 0`. -/
theorem exists_sum_substFiber_ne_zero {k : Type*} [AddCommMonoid k] (f : (Fin N → ℕ) → k)
    (hf : f ≠ 0) : ∃ M : ℕ, ∀ P, M < P → ∃ n, ∑ μ ∈ substFiber P n, f μ ≠ 0 := by
  classical
  obtain ⟨ν, hν, huniq⟩ := exists_unique_substWeight f hf
  refine ⟨∑ u, ν u, fun P hP => ⟨substWeight P ν, ?_⟩⟩
  have hP1 : 1 ≤ P := by omega
  rw [sum_eq_single ν]
  · exact hν
  · intro μ hμ hne
    by_contra h
    exact hne (huniq P hP μ h ((mem_substFiber hP1).mp hμ))
  · intro h
    exact absurd ((mem_substFiber hP1).mpr rfl) h

/-- With `P = p^m`, `p ≥ 2`: the substituted series is nonzero for all sufficiently large `m`. -/
theorem eventually_sum_substFiber_ne_zero {k : Type*} [AddCommMonoid k] (f : (Fin N → ℕ) → k)
    (hf : f ≠ 0) {p : ℕ} (hp : 2 ≤ p) :
    ∃ m₀, ∀ m ≥ m₀, ∃ n, ∑ μ ∈ substFiber (p ^ m) n, f μ ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_sum_substFiber_ne_zero f hf
  refine ⟨M + 1, fun m hm => hM _ ?_⟩
  calc M < M + 1 := Nat.lt_succ_self M
    _ ≤ m := hm
    _ < p ^ m := Nat.lt_pow_self (by omega)

end SectionConjecture

