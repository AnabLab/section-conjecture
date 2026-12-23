import Mathlib.Analysis.SpecificLimits.Basic
import SectionConjecture.LogBound.FlagLimits.Profile

/-!
# Geometric readings from a common profile

Lemma 15.2 (`lem:source`), Theorem 17.4 (`thm:short`). Preserve
the full grading and each of the single-subgroup probes.
-/

open Filter Topology

namespace SectionConjecture.LogBound.FlagLimits

noncomputable section

open Flags Axis

namespace Valid

variable {b : ℕ} {C : ℝ} {z : Profile} (h : Valid b C z)

include h

/-- The shift of the reading in the segment inequality cancels
the quadratic CAT(0) term. -/
theorem segment {t T : ℕ} (ht : t < T) :
    Segment t T (-z (signal 0)) (reading b z t) (reading b z T) := by
  have hn : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_le t).trans_lt ht
  have e : (t : ℝ) ^ 2 * speed b z = ((t : ℝ) / T) ^ 2 * (T ^ 2 * speed b z) := by
    field_simp
  refine ⟨e, ?_⟩
  rw [h.square, h.square, e]
  change _ ≤ _ + _ - _ * ((T : ℝ) ^ 2 * speed b z)
  linarith only [h.along t T ht]

/-- Take the reading time to infinity only after fixing the mean.
The error is bounded by the common cold allowance divided by 2T. -/
theorem individual {j : ℕ} (hj : j < b) :
    Tendsto (fun T : ℕ => z (probe (j+1) T) / (2 * T)) atTop (𝓝 (z (len (j+1)))) := by
  have hd : Tendsto (fun T : ℕ => z (signal 0) / 2 / T + z (len (j+1)))
      atTop (𝓝 (z (len (j+1)))) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop
      (z (signal 0) / 2)).add_const (z (len (j+1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    rw [le_div_iff₀ (by positivity : 0 < 2 * (T : ℝ)), add_mul, div_mul_eq_mul_div]
    convert h.near j hj T using 1
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with T hT
    rw [div_le_iff₀ (by positivity : 0 < 2 * (T : ℝ)), mul_comm]
    exact h.far j hj T

/-- Aggregate the grading contributions, including the zero-th
piece, before the telescoping step in Lemma 15.2. -/
theorem grading (t : ℕ) :
    (∑ j ∈ Finset.range (b+1), ((t : ℝ) ^ 2 * z (layer j) -
       2 * (t : ℝ) * j * (z (len j) - z (len (j+1))) + z (loss j))) ≤
      (reading b z t).rms ^ 2 := by
  have ht := telescope (fun j => z (len j)) b h.stop
  have he : (∑ j ∈ Finset.range (b+1),
      2 * (t : ℝ) * j * (z (len j) - z (len (j+1)))) = 2 * t * amount b z := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ht, amount]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, he, ← Finset.mul_sum, h.square]
  change (t : ℝ) ^ 2 * speed b z - _ + _ ≤ _
  linarith only [h.grade t]

/-- All inputs to Lemma 15.2 for this measured flag. -/
def geometric (t : ℕ) : Geometric t C (amount b z) (reading b z t) where
  b := b
  length j := z (len j)
  stop := h.stop
  total := rfl
  cold := -z (signal 0)
  cold_nonneg := neg_nonneg.mpr (by simpa using h.positive 0)
  cold_le := neg_le.mp (show -C ≤ z (signal 0) from (h.bounded (signal 0)).1)
  ray := reading b z
  segment _ ht := h.segment ht
  single j T := z (probe j T) / (2 * T)
  limit _ hj := h.individual hj
  nested T _ := by
    rw [rate, h.value]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.nested _) (by positivity)
  anchor j := (t : ℝ) ^ 2 * z (layer j)
  residual j := z (loss j)
  nonneg j _ := (show z (loss j) ∈ Set.Icc 0 C from h.bounded (loss j)).1
  decompose := by rw [← Finset.mul_sum]; rfl
  grading := h.grading t

end Valid

end
end SectionConjecture.LogBound.FlagLimits
