import SectionConjecture.LogBound.FlagMetric.Chain

/-!
# Uniform size bounds for a flag

Sections 15–17. The squared speed is at most the square of the
number of positive levels times the logarithm of the label count.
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

variable [ExactWireKit M]

/-- Log size can only decrease on a restriction. -/
theorem cut_le {i : Hom A B} (hi : i.Inj) : A.cost ≤ B.cost := by
  have h := ExactWireKit.balance hi.ses
  exact (le_add_of_nonneg_right (ExactWireKit.cost_nonneg _)).trans_eq h

/-- Each positive level is measured on a subgroup of the original group. -/
theorem weight_bound (f : Chain B) : 0 ≤ f.weight ∧ f.weight ≤ (f.count : ★ ℝ) * B.cost := by
  induction f with
  | stop => simp [weight, count]
  | step i p hi e he f ih =>
    rw [weight, count, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h := cut_le hi.inj
    exact ⟨add_nonneg ih.1 (ExactWireKit.cost_nonneg _), add_le_add
      (ih.2.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) h⟩

/-- The upper bound is independent of the metric test time. -/
theorem speed_bound (f : Chain B) :
    0 ≤ f.speed ∧ f.speed ≤ (f.count : ★ ℝ) ^ 2 * B.cost := by
  induction f with
  | stop => simp [speed, count]
  | @step A B C i p hi e he f ih =>
    have h := f.weight_bound
    rw [speed, count, Nat.cast_add, Nat.cast_one]
    refine ⟨add_nonneg (add_nonneg ih.1 (mul_nonneg (by norm_num) h.1))
      (ExactWireKit.cost_nonneg _), ?_⟩
    calc
      _ ≤ (f.count : ★ ℝ) ^ 2 * A.cost + 2 * (f.count * A.cost) + A.cost :=
        add_le_add (add_le_add ih.2 (mul_le_mul_of_nonneg_left h.2 (by norm_num))) le_rfl
      _ = (f.count + 1 : ★ ℝ) ^ 2 * A.cost := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cut_le hi.inj) (sq_nonneg _)

end Chain

end
end SectionConjecture.LogBound.FlagMetric
