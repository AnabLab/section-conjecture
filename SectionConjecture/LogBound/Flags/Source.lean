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
  have hT : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_le t).trans_lt ht
  have hs : 0 ≤ (t : ℝ) / T := by positivity
  have hrate : 2 * (t : ℝ) * rate T R = (t : ℝ) / T * R.value := by
    unfold rate; field_simp
  have := h.convex
  rw [hrate, Reading.value, Reading.value, h.scale]
  nlinarith [mul_nonneg hs hc]

/-- Lemma 15.2 (`lem:source`), the upper bound for the sum of
restriction lengths. Apply `Segment.estimate` and `nested`, then
pass to the limit of the fixed finite sum using `limit`. -/
theorem Geometric.upper (s : Geometric t C m r) : 2 * (t : ℝ) * m ≤ r.value + C := by
  have hlim : Tendsto (fun T => 2 * (t : ℝ) * ∑ j ∈ Finset.range s.b, s.single (j+1) T)
      atTop (𝓝 (2 * (t : ℝ) * m)) := by
    have h := (tendsto_finsetSum _ fun j hj => s.limit j (Finset.mem_range.mp hj)).const_mul
      (2 * (t : ℝ))
    rwa [s.total] at h
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop t] with T hT
  calc 2 * (t : ℝ) * ∑ j ∈ Finset.range s.b, s.single (j+1) T
      ≤ 2 * (t : ℝ) * rate T (s.ray T) := by gcongr; exact s.nested T hT
    _ ≤ r.value + s.cold := (s.segment T hT).estimate hT s.cold_nonneg
    _ ≤ r.value + C := by linarith [s.cold_le]

/-- Lemma 15.2 (`lem:source`), summation by parts for the
graded pieces. Include the piece of index zero and use the
vanishing condition just beyond the final index. -/
theorem telescope (a : ℕ → ℝ) (b : ℕ) (h : a (b+1) = 0) :
    (∑ j ∈ Finset.range (b+1), (j : ℝ) * (a j - a (j+1))) =
      ∑ j ∈ Finset.range b, a (j+1) := by
  have key : ∀ n, (∑ j ∈ Finset.range (n+1), (j : ℝ) * (a j - a (j+1))) =
      (∑ j ∈ Finset.range n, a (j+1)) - n * a (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast
      ring
  rw [key, h, mul_zero, sub_zero]

/-- Lemma 15.2 (`lem:source`), the other direction. Expand the
graded inequality and use `telescope`. The sum of the residual
squared distances is nonnegative. -/
theorem Geometric.lower (s : Geometric t C m r) : r.value ≤ 2 * (t : ℝ) * m := by
  have hg := s.grading
  have hres : 0 ≤ ∑ j ∈ Finset.range (s.b+1), s.residual j :=
    Finset.sum_nonneg fun j hj => s.nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hmid : (∑ j ∈ Finset.range (s.b+1),
      2 * (t : ℝ) * j * (s.length j - s.length (j+1))) = 2 * (t : ℝ) * m := by
    simp_rw [mul_assoc, ← Finset.mul_sum, telescope s.length s.b s.stop, s.total]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← s.decompose, hmid] at hg
  rw [Reading.value]
  linarith

/-- Applying Lemma 15.2 to the five complex references. -/
theorem source {D : ℝ} {n : Test → ℝ} {g : Test → Reading}
    (hd : ∀ j, (g j).rms ≤ D) (s : ∀ j, Geometric t C (n j) (g j)) :
    Source t C D n g :=
  ⟨hd, fun j => (s j).lower, fun j => (s j).upper⟩

end
end SectionConjecture.LogBound.Flags
