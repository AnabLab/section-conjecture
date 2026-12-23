import SectionConjecture.LogBound.Complexity.Expression
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-!
# A finite expansion before collection of like terms

For Lemma 12.2, distribute the additions and products of each
polynomial expression. At most 2^N terms occur for N leaves and
each term has absolute value at most B^N on its coefficient if
B ≥ 1 bounds the fixed constants at that place. Keeping the terms
separate lets one use the ultrametric inequality at finite places.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Complexity

noncomputable section

variable {k σ : Type} [Field k] {S : Set k} {p q : MvPolynomial σ k} {a b : ℕ}

/-- A finite expression as monomials, possibly with repetitions. -/
structure Expansion (S : Set k) (p : MvPolynomial σ k) (a : ℕ) where
  ι : Type
  [finite : Fintype ι]
  count : Fintype.card ι ≤ 2 ^ a
  index : ι → σ →₀ ℕ
  value : ι → k
  sum : p = ∑ i, monomial (index i) (value i)
  size : ∀ (v : AbsoluteValue k ℝ) (B : ℝ), 1 ≤ B → (∀ x ∈ S, v x ≤ B) →
    ∀ i, v (value i) ≤ B ^ a

attribute [instance] Expansion.finite

namespace Expansion

def single (m : σ →₀ ℕ) (x : k) (hx : x ∈ S ∨ x = 1) :
    Expansion S (monomial m x) 1 where
  ι := Unit
  count := by simp
  index _ := m
  value _ := x
  sum := by rw [Fintype.sum_unique]
  size v B hB hs _ := by
    rw [pow_one]
    rcases hx with hx | rfl
    · exact hs _ hx
    · rwa [map_one]

def increase (P : Expansion S p a) (h : a ≤ b) : Expansion S p b where
  ι := P.ι
  count := P.count.trans (Nat.pow_le_pow_right (by decide) h)
  index := P.index
  value := P.value
  sum := P.sum
  size v B hb hs i := (P.size v B hb hs i).trans (pow_le_pow_right₀ hb h)

theorem count_add (ha : 0 < a) (hb : 0 < b) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) := by
  have h : max a b + 1 ≤ a + b := by omega
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_succ, Nat.mul_two] at hl
  exact (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))).trans hl

def add (P : Expansion S p a) (Q : Expansion S q b) (ha : 0 < a) (hb : 0 < b) :
    Expansion S (p + q) (a + b) where
  ι := P.ι ⊕ Q.ι
  count := by
    rw [Fintype.card_sum]
    exact (Nat.add_le_add P.count Q.count).trans (count_add ha hb)
  index := Sum.elim P.index Q.index
  value := Sum.elim P.value Q.value
  sum := by rw [Fintype.sum_sum_type]; exact congrArg₂ (· + ·) P.sum Q.sum
  size v B hB hs i := by
    cases i with
    | inl i => exact (P.size v B hB hs i).trans (pow_le_pow_right₀ hB (Nat.le_add_right _ _))
    | inr i => exact (Q.size v B hB hs i).trans (pow_le_pow_right₀ hB (Nat.le_add_left _ _))

def mul (P : Expansion S p a) (Q : Expansion S q b) : Expansion S (p * q) (a + b) where
  ι := P.ι × Q.ι
  count := by rw [Fintype.card_prod, pow_add]; exact Nat.mul_le_mul P.count Q.count
  index i := P.index i.1 + Q.index i.2
  value i := P.value i.1 * Q.value i.2
  sum := by
    refine (congrArg₂ (· * ·) P.sum Q.sum).trans ?_
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [monomial_mul_monomial]
  size v B hB hs i := by
    rw [map_mul, pow_add]
    exact mul_le_mul (P.size v B hB hs _) (Q.size v B hB hs _) (v.nonneg _)
      (pow_nonneg (le_trans zero_le_one hB) _)

end Expansion

/-- Expand a polynomial while preserving its original leaf count. -/
theorem Built.expansion {w : σ → ℕ} {m : ℕ} (h : Built S w p a m) :
    Nonempty (Expansion S p a) := by
  induction h with
  | @const x hx => exact ⟨Expansion.single 0 x (.inl hx)⟩
  | var i => exact ⟨Expansion.single (Finsupp.single i 1) 1 (.inr rfl)⟩
  | add hp hq h g => exact ⟨h.some.add g.some hp.pos hq.pos⟩
  | mul _ _ h g => exact ⟨h.some.mul g.some⟩
  | increase _ ha _ h => exact ⟨h.some.increase ha⟩

end
end SectionConjecture.LogBound.Complexity
