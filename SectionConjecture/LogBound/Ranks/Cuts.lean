import SectionConjecture.LogBound.Ranks.Evaluation
import SectionConjecture.LogBound.RankTable

/-!
# Passing from bounded intersections to zero limiting loss

For each interval the lattice map takes inverse images from the
coefficient block. Its top element is Uⱼ. This need not be the top
element of the ambient lattice. We keep this factor in finite meets.
-/

namespace SectionConjecture.LogBound.Ranks

noncomputable section

variable {h d : ℕ} {α : Type} [Lattice α] [OrderTop α] (a : Readings h d α)

/-- Inverse images from one coefficient block of §16. The width is
allowed to vary along the sequence. The last field is the hot bound
of §15 for subgroups of uniformly bounded size in the quotient
Uⱼ / Uⱼ₊₁. The subgroup below the interval is kept in full. -/
structure Cut (j : ℕ) where
  pull : Tests h d → α
  top : pull ⊤ = a.U j
  bot : pull ⊥ = a.U (j+1)
  inf : ∀ X Y, pull (X ⊓ Y) = pull X ⊓ pull Y
  eval : ∀ ν, pull (test ν) = a.D j ν
  hot : ∀ S : Tests h d, (∃ N : ℕ, ∀ b, Nat.card (S b) ≤ N) → a.m (pull S) ≤ a.m (pull ⊥)

variable {a} {j : ℕ}

namespace Cut

variable (c : Cut a j)

/-- Theorem 17.4 (`thm:short`), intersection of inverse images,
also for an empty collection. Use induction, `c.inf` and `c.top`. -/
theorem meet (q : Finset (Request h d)) :
    c.pull (q.inf test) = a.U j ⊓ q.inf (a.D j) := by
  classical
  induction q using Finset.induction_on with
  | empty => simp [c.top]
  | @insert ν q h ih =>
    rw [Finset.inf_insert, Finset.inf_insert, c.inf, c.eval, ih, inf_left_comm]

omit [OrderTop α] in
theorem below (c : Cut a j) (ν : Request h d) : a.D j ν ≤ a.U j := by
  rw [← inf_eq_left, ← c.eval, ← c.top, ← c.inf, inf_top_eq]

theorem no_loss (c : Cut a j) :
    a.m (a.U j ⊓ Finset.univ.inf (a.D j)) ≤ a.m (a.U (j+1)) := by
  rw [← c.meet, ← c.bot]
  exact c.hot _ ⟨_, bounded_kernel h d⟩

end Cut

/-- Common restriction data prior to the evaluation determinant. -/
structure Common (a : Readings h d α) : Prop where
  length : Length a.m
  inter : a.U 0 ⊓ a.pcC ≤ a.pc
  join : a.U 0 ⊔ a.pcC ≤ a.plus
  cuts : ∀ j < a.s+1, Nonempty (Cut a j)

/-- Restrictions in Theorem 17.4 (`thm:short`). -/
theorem Common.restrictions (ha : Common a) : a.Restrictions :=
  ⟨ha.length, ha.inter, ha.join, fun j hj => (ha.cuts j hj).some.below,
    fun j hj => (ha.cuts j hj).some.no_loss⟩

end
end SectionConjecture.LogBound.Ranks
