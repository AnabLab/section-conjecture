import SectionConjecture.LogBound.Comparison
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Reading an entire geometric flag at infinity

We use integral times going to infinity. All hypotheses up to grading
and the individual reading formula are affine in the squared distances,
so they apply after taking the common mean. These hypotheses are used
only at infinity, never for an arbitrary receiving point.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Flags

noncomputable section

def rate (t : ℕ) (r : Reading) : ℝ := r.value / (2 * (t : ℝ))

/-- Squared-distance inequality from cold to the point at time T,
at fraction t/T. The cold entry is a squared distance. -/
structure Segment (t T : ℕ) (cold : ℝ) (r R : Reading) : Prop where
  scale : r.anchorSq = ((t : ℝ) / T) ^ 2 * R.anchorSq
  convex : r.rms ^ 2 ≤
    (1 - (t : ℝ) / T) * cold + ((t : ℝ) / T) * R.rms ^ 2 -
      (t : ℝ) / T * (1 - (t : ℝ) / T) * R.anchorSq

/-- The inputs used in Lemma 15.2 (`lem:source`) for one flag at
time t, with individual asymptotic readings and the full grading.
Term 0 represents the whole group. Only terms 1 through b are read.
The functions giving graded anchor and residual distances are squared. -/
structure Geometric (t : ℕ) (C m : ℝ) (r : Reading) where
  b : ℕ
  length : ℕ → ℝ
  stop : length (b + 1) = 0
  total : (∑ j ∈ Finset.range b, length (j+1)) = m
  cold : ℝ
  cold_nonneg : 0 ≤ cold
  cold_le : cold ≤ C
  ray : ℕ → Reading
  segment : ∀ T > t, Segment t T cold r (ray T)
  single : ℕ → ℕ → ℝ
  limit : ∀ j < b, Tendsto (single (j+1)) atTop (𝓝 (length (j+1)))
  nested : ∀ T > t, (∑ j ∈ Finset.range b, single (j+1) T) ≤ rate T (ray T)
  anchor : ℕ → ℝ
  residual : ℕ → ℝ
  nonneg : ∀ j ≤ b, 0 ≤ residual j
  decompose : r.anchorSq = ∑ j ∈ Finset.range (b+1), anchor j
  grading : (∑ j ∈ Finset.range (b+1),
    (anchor j - 2 * (t : ℝ) * j * (length j - length (j+1)) + residual j)) ≤ r.rms ^ 2

variable {t T : ℕ} {C m cold : ℝ} {r R : Reading}

/-- Lemma 15.2 (`lem:source`), interpolation at t along a ray.
Multiply the CAT(0) inequality by T², use the scale identity,
then bound (1 − t/T) times the cold distance squared by cold. -/
theorem Segment.estimate (h : Segment t T cold r R) (ht : t < T) (hc : 0 ≤ cold) :
    2 * (t : ℝ) * rate T R ≤ r.value + cold := by
  sorry

/-- Lemma 15.2 (`lem:source`), the upper bound for the sum of
restriction lengths. Apply `Segment.estimate` and `nested`, then
pass to the limit of the fixed finite sum using `limit`. -/
theorem Geometric.upper (s : Geometric t C m r) : 2 * (t : ℝ) * m ≤ r.value + C := by
  sorry

/-- Lemma 15.2 (`lem:source`), summation by parts for the
graded pieces. Include the piece of index zero and use the
vanishing condition just beyond the final index. -/
theorem telescope (a : ℕ → ℝ) (b : ℕ) (h : a (b+1) = 0) :
    (∑ j ∈ Finset.range (b+1), (j : ℝ) * (a j - a (j+1))) =
      ∑ j ∈ Finset.range b, a (j+1) := by
  sorry

/-- Lemma 15.2 (`lem:source`), the other direction. Expand the
graded inequality and use `telescope`. The sum of the residual
squared distances is nonnegative. -/
theorem Geometric.lower (s : Geometric t C m r) : r.value ≤ 2 * (t : ℝ) * m := by
  sorry

/-- Applying Lemma 15.2 to the five complex references. -/
theorem source {D : ℝ} {n : Test → ℝ} {g : Test → Reading}
    (hd : ∀ j, (g j).rms ≤ D) (s : ∀ j, Geometric t C (n j) (g j)) :
    Source t C D n g :=
  ⟨hd, fun j => (s j).lower, fun j => (s j).upper⟩

end
end SectionConjecture.LogBound.Flags
