import SectionConjecture.LogBound.RaySizes.Counts

/-!
# Logarithmic speeds of the two rows

Sections 15, 16 and 20. For a fixed level, its total log size is
the sum over the coordinates still recorded there. The formula
also holds at zero, past the last tap, and for trivial ranges.
-/

namespace SectionConjecture.LogBound.RaySizes

noncomputable section
open Flags
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} {D : Chain A}
    {c : Chart A n} {p q : Profile}

/-- The log size of one arbitrary coordinate range. -/
def weight (f : AddChar A ℂ → AddChar A ℂ) : ℝ :=
  Real.log (Nat.card (Set.range f) : ℝ)

/-- An inactive coordinate contributes zero. -/
theorem visible (f : AddChar A ℂ → AddChar A ℂ) (k i : ℕ) :
    weight (above f k i) = if i ≤ k then weight f else 0 := by
  by_cases h : i ≤ k
  · rw [above, ite_eq_left h, ite_eq_left h]
  · rw [above, ite_eq_right h, ite_eq_right h, weight]
    have hr : Set.range (fun _ : AddChar A ℂ => (0 : AddChar A ℂ)) = {0} := by
      ext x; simp
    rw [hr]
    simp

variable [Finite A]

/-- Non-emptiness includes the singleton mask. -/
theorem positive (f : AddChar A ℂ → AddChar A ℂ) :
    0 < (Nat.card (Set.range f) : ℝ) := by
  let := Fintype.ofFinite A
  exact_mod_cast Nat.card_pos (α := Set.range f)

/-- Exact level-by-level sum, independent of the choice of chart. -/
theorem level (h : c.Reads D p) (i : ℕ) :
    Real.log (Nat.card (D i) : ℝ) =
      ∑ j ∈ Finset.range n, ((if i ≤ p.u j then weight (c.u j) else 0) +
        if i ≤ p.v j then weight (c.v j) else 0) := by
  rw [← product h i, Nat.cast_prod]
  simp_rw [Nat.cast_mul]
  rw [Real.log_prod fun _ _ => (mul_pos (positive _) (positive _)).ne']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_mul (positive _).ne' (positive _).ne', ← visible, ← visible]
  rfl

end
end SectionConjecture.LogBound.RaySizes
