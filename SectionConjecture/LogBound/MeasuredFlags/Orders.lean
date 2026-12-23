import SectionConjecture.LogBound.MeasuredFlags.Bounds
import SectionConjecture.LogBound.Shear.Copies

/-!
# A common bound for both registers

At the paired scales of §15, an order bound on the combined
label gives the same normalized bound for each marginal and the
whole register.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Register (cost)
open Shear (twice whole)

variable {A B : ℕ → Type} {u w : ℕ → ℕ} {l : Filter ℕ}
variable {N : ℕ}

/-- At each ordinary label k, the combined one-list order
is eventually bounded by k to a prescribed power. -/
def Orders (A B : ℕ → Type) (w : ℕ → ℕ) (l : Filter ℕ) (N : ℕ) : Prop :=
  ∀ᶠ j in l, Nat.card (A (w j)) * Nat.card (B (w j)) ≤ w j ^ N

variable [∀ k, Alphabet (A k)] [∀ k, Alphabet (B k)]

/-- The index square and the double copy cancel exactly.
Zero logarithms are allowed. -/
theorem paired_cost {j : ℕ} (h : u j = w j ^ 2) (b : Nat.card (A (w j)) ≤ w j ^ N) :
    cost u (twice (fun i => A (w i))) j ≤ N := by
  change Real.log (Nat.card (A (w j) × A (w j)) : ℝ) / Real.log (u j) ≤ _
  rw [Nat.card_prod, ← sq, h, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    mul_div_mul_left _ _ (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
  rcases (Real.log_natCast_nonneg (w j)).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact Nat.cast_nonneg _
  apply (div_le_iff₀ hp).mpr
  rw [← Real.log_pow]
  apply Real.log_le_log
  · exact_mod_cast Nat.card_pos
  · exact_mod_cast b

namespace Orders

variable (b : Orders A B w l N) (hu : ∀ᶠ j in l, u j = w j ^ 2)

include b hu

/-- Bound for the first marginal. -/
theorem first : ∀ᶠ j in l, cost u (twice (fun i => A (w i))) j ≤ N := by
  filter_upwards [b, hu] with j h e
  exact paired_cost e ((Nat.le_mul_of_pos_right _ (Nat.card_pos (α := B (w j)))).trans h)

/-- Bound for the scalar marginal. -/
theorem second : ∀ᶠ j in l, cost u (twice (fun i => B (w i))) j ≤ N := by
  filter_upwards [b, hu] with j h e
  exact paired_cost e ((Nat.le_mul_of_pos_left _ (Nat.card_pos (α := A (w j)))).trans h)

/-- Bound for the whole register with paired labels. -/
theorem total :
    ∀ᶠ j in l, cost u (whole (fun i => A (w i)) (fun i => B (w i))) j ≤ N := by
  filter_upwards [b, hu] with j h e
  apply paired_cost (A := fun k => A k × B k) e
  exact (Nat.card_prod (α := A (w j)) (β := B (w j))).trans_le h

end Orders

end
end SectionConjecture.LogBound.MeasuredFlags
