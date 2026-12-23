import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Order

/-!
# Size of polynomial expressions in Lemma 12.2

Count leaves in an expression using constants from a fixed set S and
variables. Independently track a weighted degree, used to count only
the Lie variables. At a sum the first bound adds but the second takes
the maximum. At a product both bounds add.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Complexity

noncomputable section

variable {k σ τ : Type} [Field k]

/-- `Built S w p N m` means that p has a formula over S with at most
N leaves and weighted degree at most m, as witnessed by the formula.
The counts need not be minimal. -/
inductive Built (S : Set k) (w : σ → ℕ) : MvPolynomial σ k → ℕ → ℕ → Prop
  | const {a : k} (ha : a ∈ S) : Built S w (C a) 1 0
  | var (i : σ) : Built S w (X i) 1 (w i)
  | add {p q : MvPolynomial σ k} {a b m n : ℕ} (hp : Built S w p a m) (hq : Built S w q b n) :
      Built S w (p + q) (a + b) (max m n)
  | mul {p q : MvPolynomial σ k} {a b m n : ℕ} (hp : Built S w p a m) (hq : Built S w q b n) :
      Built S w (p * q) (a + b) (m + n)
  | increase {p : MvPolynomial σ k} {a b m n : ℕ} (hp : Built S w p a m)
      (hab : a ≤ b) (hmn : m ≤ n) : Built S w p b n

namespace Built

variable {S T : Set k} {w : σ → ℕ} {p : MvPolynomial σ k} {a m : ℕ}

/-- The number of leaves is always positive. -/
theorem pos (hp : Built S w p a m) : 0 < a := by
  induction hp <;> omega

/-- Enlarge the permitted finite set of constants. -/
theorem enlarge (hp : Built S w p a m) (hst : S ⊆ T) : Built T w p a m := by
  induction hp with
  | const ha => exact .const (hst ha)
  | var i => exact .var i
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g
  | increase _ ha hm ih => exact ih.increase ha hm

/-- Substitution multiplies the leaf count by the largest cost of
one entry. A variable of weight zero must remain free of all the
variables of positive weight. -/
theorem compose (hp : Built S w p a m) {v : τ → ℕ} {b n : ℕ} (hb : 1 ≤ b)
    (f : σ → MvPolynomial τ k) (hf : ∀ i, Built S v (f i) b (w i * n)) :
    Built S v (aeval f p) (a * b) (m * n) := by
  induction hp with
  | const ha =>
    rw [aeval_C, one_mul, zero_mul]
    exact (Built.const ha).increase hb le_rfl
  | var i =>
    rw [aeval_X, one_mul]
    exact hf i
  | add _ _ h g =>
    rw [map_add, add_mul]
    exact (h.add g).increase le_rfl (max_le (Nat.mul_le_mul_right _ (le_max_left _ _))
      (Nat.mul_le_mul_right _ (le_max_right _ _)))
  | mul _ _ h g =>
    rw [map_mul, add_mul, add_mul]
    exact h.mul g
  | increase _ ha hm ih =>
    exact ih.increase (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hm)

/-- Any fixed polynomial has finite cost. This choice is independent
of the weights and their common upper bound. -/
theorem fixed (p : MvPolynomial σ k) :
    ∃ (S : Set k) (a : ℕ), S.Finite ∧ 1 ≤ a ∧
      ∀ (w : σ → ℕ) (m : ℕ), (∀ i, w i ≤ m) → Built S w p a (a * m) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    exact ⟨{x}, 1, Set.finite_singleton x, le_rfl,
      fun _ _ _ => (Built.const (Set.mem_singleton x)).increase le_rfl (Nat.zero_le _)⟩
  | add p q hp hq =>
    obtain ⟨S, a, hs, ha, ha'⟩ := hp
    obtain ⟨T, b, ht, hb, hb'⟩ := hq
    refine ⟨S ∪ T, a + b, hs.union ht, ha.trans (Nat.le_add_right _ _), ?_⟩
    intro w m hm
    have f := (ha' w m hm).enlarge (Set.subset_union_left (t := T))
    have g := (hb' w m hm).enlarge (Set.subset_union_right (s := S))
    rw [add_mul]
    exact (f.add g).increase le_rfl (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  | mul_X p j hp =>
    obtain ⟨S, a, hs, _, ha⟩ := hp
    refine ⟨S, a + 1, hs, Nat.succ_pos a, ?_⟩
    intro w m hm
    rw [add_mul, one_mul]
    exact ((ha w m hm).mul (.var j)).increase le_rfl (Nat.add_le_add_left (hm j) _)

/-- Use one choice across any fixed finite list. -/
theorem family [Finite τ] (p : τ → MvPolynomial σ k) :
    ∃ (S : Set k) (a : ℕ), S.Finite ∧ 1 ≤ a ∧
      ∀ (w : σ → ℕ) (m : ℕ), (∀ i, w i ≤ m) → ∀ j, Built S w (p j) a (a * m) := by
  choose T b ht hb hf using fun j => fixed (p j)
  obtain ⟨N, hN⟩ := Finite.exists_le b
  refine ⟨⋃ j, T j, N + 1, Set.finite_iUnion ht, Nat.succ_pos _, ?_⟩
  intro w m hm j
  have h := Nat.le_succ_of_le (hN j)
  exact ((hf j w m hm).enlarge (Set.subset_iUnion T j)).increase h (Nat.mul_le_mul_right _ h)

end Built

end
end SectionConjecture.LogBound.Complexity
