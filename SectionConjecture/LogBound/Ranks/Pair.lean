import SectionConjecture.LogBound.Flags.Source
import SectionConjecture.LogBound.Ranks.Interval

/-!
# Two-subgroup readings in §15 (`sec:metric`)

All these functions are evaluated in the common complex calculation.
A single limiting length assigns values to every sequence of subgroups.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Ranks

open Flags

noncomputable section

variable {α : Type} [Lattice α] {m : α → ℝ}

/-- Geometric readings for the convolution of two subgroups.
At positive t the two-step flag has sum and intersection as its
successive positive levels. -/
structure Pair (m : α → ℝ) where
  mono : Monotone m
  one : α → ℕ → ℝ
  limit : ∀ X, Tendsto (one X) atTop (𝓝 (m X))
  two : α → α → ℕ → Reading
  combine : ∀ X Y t, 0 < t → one X t + one Y t ≤ rate t (two X Y t)
  cap : ℝ
  geometric : ∀ X Y t, 0 < t →
    Geometric t cap (m (X ⊔ Y) + m (X ⊓ Y)) (two X Y t)

/-- End of §15 (`sec:metric`). Apply Lemma 15.2 (`Geometric.lower`
in numerator form) to the two-step flag, divide by 2t, and let
t tend to infinity in (15.1) (`eq:combine`). -/
theorem Pair.length (s : Pair m) : Length m := by
  refine ⟨s.mono, fun X Y => le_of_tendsto ((s.limit X).add (s.limit Y)) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine (s.combine X Y t ht).trans ?_
  rw [rate, div_le_iff₀' (by positivity), add_comm (m (X ⊓ Y))]
  exact (s.geometric X Y t ht).lower

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] {l : Filter ℕ}
  {h d : ℕ} {a : Readings h d (Restrictions A)}

/-- The two constant-coordinate inclusions and the block projections
in the raw first register of §§16–17. -/
structure CommonData (l : Filter ℕ) (a : Readings h d (Restrictions A)) where
  pair : Pair a.m
  hot : Hot l a.m
  inter : a.U 0 ⊓ a.pcC ≤ a.pc
  join : a.U 0 ⊔ a.pcC ≤ a.plus
  interval : ∀ j < a.s+1, Interval a j

/-- One restriction lattice for the whole family of requests. -/
theorem CommonData.common [∀ k, Finite (A k)] (s : CommonData l a) (hl : l ≤ atTop) :
    Common a :=
  ⟨s.pair.length, s.inter, s.join, fun j hj => ⟨(s.interval j hj).cut hl s.hot⟩⟩

end
end SectionConjecture.LogBound.Ranks
