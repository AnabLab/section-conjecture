import SectionConjecture.LogBound.Volume.Pivots
import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.SmallMean
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate

/-!
# First moments for an entire list of marked lifts

Section 23.4, before equations (23.1)–(23.3). The first moments
come from [S], Proposition `prop:comparison-volume`. No independence
between terms in the list is required.
-/

namespace SectionConjecture.LogBound.RowMean

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison MeasureTheory
open Filter Topology
open SectionConjecture.LogBound.Volume

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : Set Ω}
  {b c R : ℝ} {n : ℕ}

/-- Normalized sum of absolute deviations controls the deviation
of the score. The order of the labels can be arbitrary. -/
theorem score_le (hR : 0 < R) (a b : Fin n → ℝ) :
    |score R a - score R b| ≤ ∑ i, (n : ℝ)⁻¹ * (|a i - b i| / R) := by
  rw [score, score, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos hR,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]

/-- Sum first moments on the same space. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {r : ι → ℝ}
    (h : ∀ i, Fund μ (f i) (r i)) :
    Fund μ (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.of_forall fun _ => le_rfl, integrable_zero _ _ _, by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

variable [IsFiniteMeasure μ]

/-- The row estimate as a nonnegative cost on the full probability
space. It vanishes outside the chosen good event. -/
theorem single (hm : MeasurableSet m) (hR : 0 < R)
    {f : Ω → ℝ} {a : ℝ} (h : Tracks μ m f a (b * R)) :
    Fund μ (m.indicator (fun z => |f z - a| / R)) b := by
  have hi := ((h.integrable.sub (integrableOn_const (C := a))).abs).div_const R
  refine ⟨.of_forall (Set.indicator_nonneg fun _ _ => by positivity),
    (integrable_indicator_iff hm).mpr hi, ?_⟩
  rw [integral_indicator hm, integral_div, div_le_iff₀ hR]
  exact h.bound

/-- Equation immediately before (23.1). The count n of lifts,
markings and windows cancels before conditioning. -/
theorem averaged (hm : MeasurableSet m) (hR : 0 < R) (hn : 0 < n)
    {f : Fin n → Ω → ℝ} {a : Fin n → ℝ}
    (h : ∀ i, Tracks μ m (f i) (a i) (b * R)) :
    Fund μ (m.indicator (fun z => |score R (fun i => f i z) - score R a|)) b := by
  let e (i : Fin n) := m.indicator (fun z => |f i z - a i| / R)
  have he := sum Finset.univ (f := fun i z => (n : ℝ)⁻¹ * e i z)
    (fun i => (single hm hR (h i)).scale (by positivity : 0 ≤ (n : ℝ)⁻¹))
  have hb : ∑ _i : Fin n, (n : ℝ)⁻¹ * b = b := by
    simp [hn.ne']
  rw [hb] at he
  apply he.mono
  · have hi : Measurable fun z => score R (fun i => m.indicator (f i) z) := by
      unfold score
      exact Finset.measurable_fun_sum _ (fun i _ =>
        measurable_const.mul ((h i).measurable.div_const _))
    exact ((hi.sub_const (score R a)).norm.indicator hm).aemeasurable.congr
      (.of_forall fun z => by
        by_cases hz : z ∈ m <;> simp [hz])
  · refine .of_forall fun z => ⟨Set.indicator_nonneg (fun _ _ => abs_nonneg _) _, ?_⟩
    by_cases hz : z ∈ m
    · simpa only [e, Set.indicator_of_mem hz] using score_le hR (fun i => f i z) a
    · simp [e, hz]


end
end SectionConjecture.LogBound.RowMean
