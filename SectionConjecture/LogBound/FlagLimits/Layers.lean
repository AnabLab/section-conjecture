import SectionConjecture.LogBound.FlagMetric.Speed

/-!
# Graded anchor distances

Lemma 15.2 (`lem:source`). Keep the zero-th factor when taking
both moments of the log group orders.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

namespace Chain

variable [M : World] [Arith M] {A B C : Wire}

/-- Log order of the coordinate at level j. The last piece is
the deepest restriction itself. -/
def piece : {B : Wire} → Chain B → ℕ → ★ ℝ
  | _, .stop B, 0 => B.cost
  | _, .stop _, _+1 => 0
  | _, .step (C := C) _ _ _ _ _ _, 0 => C.cost
  | _, .step _ _ _ _ _ f, j+1 => f.piece j

variable [ExactWireKit M]

/-- Log orders are nonnegative. -/
theorem piece_nonneg (f : Chain B) (j : ℕ) : 0 ≤ f.piece j := by
  induction f generalizing j with
  | stop => cases j with
    | zero => exact ExactWireKit.cost_nonneg _
    | succ => exact le_rfl
  | step i p hi e he g ih => cases j with
    | zero => exact ExactWireKit.cost_nonneg _
    | succ j => exact ih j

/-- Splitting all the coordinates counts the original group once. -/
theorem sum_piece (f : Chain B) :
    ∑ j ∈ Finset.range (f.count+1), f.piece j = B.cost := by
  induction f with
  | stop => simp [count, piece]
  | step i p hi e he g ih =>
    rw [count, Finset.sum_range_succ']
    simp only [piece, ih, ExactWireKit.balance hi]

/-- The linear statistic of the temperatures. -/
theorem first (f : Chain B) :
    (∑ j ∈ Finset.range (f.count+1), (j : ★ ℝ) * f.piece j) = f.weight := by
  induction f with
  | stop => simp [count, piece, weight]
  | step i p hi e he g ih =>
    rw [count, Finset.sum_range_succ']
    simp only [piece, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero,
      add_mul, one_mul, Finset.sum_add_distrib, ih, g.sum_piece, weight]

/-- The squared speed is the sum of the actual graded contributions. -/
theorem second (f : Chain B) :
    (∑ j ∈ Finset.range (f.count+1), (j : ★ ℝ) ^ 2 * f.piece j) = f.speed := by
  induction f with
  | stop => simp [count, piece, speed]
  | step i p hi e he g ih =>
    rw [count, Finset.sum_range_succ']
    have h (x y : ★ ℝ) : (x + 1) ^ 2 * y = x ^ 2 * y + 2 * (x*y) + y := by ring
    simp only [piece, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero, h, Finset.sum_add_distrib, ← Finset.mul_sum, ih, g.first, g.sum_piece,
      speed]

/-- The actual contribution to squared speed in working units. -/
def component (f : Chain B) (ρ : ★ ℝ) (j : ℕ) :=
  zoom ρ ((j : ★ ℝ) ^ 2 * f.piece j)

/-- The same sum identity after dividing by the logarithmic scale. -/
theorem components (f : Chain B) (ρ : ★ ℝ) :
    (∑ j ∈ Finset.range (f.count+1), f.component ρ j) = zoom ρ f.speed := by
  simp only [component, ← map_sum, second]

end Chain

end
end SectionConjecture.LogBound.FlagMetric
