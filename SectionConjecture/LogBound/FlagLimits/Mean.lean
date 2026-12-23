import SectionConjecture.LogBound.FlagLimits.Profile
import Mathlib.Analysis.Convex.Combination

/-!
# Preservation by a common weighted mean

Theorem 17.4 (`thm:short`). Even the CAT(0) and grading
requirements are affine inequalities in these coordinates.
-/

open Filter Topology

namespace SectionConjecture.LogBound.FlagLimits

noncomputable section

open Flags Axis

/-- Every coordinate is averaged with the same weights. -/
theorem convex (b : ℕ) (C : ℝ) : Convex ℝ {z | Valid b C z} := by
  intro x hx y hy u v hu hv h
  change Valid b C x at hx
  change Valid b C y at hy
  change Valid b C (u • x + v • y)
  have add (f : ℕ → Axis) (n : ℕ) :
      (∑ j ∈ Finset.range n, (u • x + v • y) (f j)) =
      u * (∑ j ∈ Finset.range n, x (f j)) + v * (∑ j ∈ Finset.range n, y (f j)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have sp : speed b (u • x + v • y) = u * speed b x + v * speed b y := add layer (b+1)
  have am : amount b (u • x + v • y) = u * amount b x + v * amount b y :=
    add (fun j => len (j+1)) b
  constructor
  · intro i
    have hb : Convex ℝ (box C i) := by cases i <;> exact convex_Icc _ _
    exact hb (hx.bounded i) (hy.bounded i) hu hv h
  · simp [hx.stop, hy.stop]
  · rw [sp]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.cap hu)
      (mul_le_mul_of_nonneg_left hy.cap hv)).trans_eq (by rw [← add_mul, h, one_mul])
  · intro t
    rw [sp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination u * hx.positive t + v * hy.positive t
  · intro t T ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination u * hx.along t T ht + v * hy.along t T ht
  · intro j hj t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination u * hx.near j hj t + v * hy.near j hj t
  · intro j hj t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination u * hx.far j hj t + v * hy.far j hj t
  · intro t
    rw [add (fun j => probe (j+1) t) b]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.nested t) hu)
      (mul_le_mul_of_nonneg_left (hy.nested t) hv)
  · intro t
    rw [add loss (b+1), am]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination u * hx.grade t + v * hy.grade t

/-- The finite calculation of Theorem 17.4 with arbitrary
nonnegative weights summing to one. -/
theorem Valid.mean {b : ℕ} {C : ℝ} {ι : Type*} [Fintype ι]
    (z : ι → Profile) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (h : ∀ i, Valid b C (z i)) : Valid b C (∑ i, w i • z i) :=
  (convex b C).sum_mem (fun i _ => hw i) h1 (fun i _ => h i)

end
end SectionConjecture.LogBound.FlagLimits
