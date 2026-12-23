import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws

/-!
# Logarithms of ordinary minors under the embedding law

Section 17.3 (`sec:ordinary6`). The unconditioned expectation
of an absolute logarithm is at most twice the absolute logarithmic
height. This estimate concerns only algebraic quantities.
-/

namespace SectionConjecture.LogBound.RowTests

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith MeasureTheory
open scoped EmbeddingLaw Real
open NumberField

variable {K : Type} [Field K] [NumberField K]

/-- Specialize the general instance before reducing the completion at infinity. -/
local instance : IsProbabilityMeasure (sky K none) :=
  instIsProbabilityMeasureRingHomCompletedAtSky none

/-- The archimedean positive part is one part of the height.
At a complex place the conjugate pair has weight two. -/
theorem positive_le (x : K) :
    (∫ σ : K →+* completedAt none, Real.posLog ‖σ x‖ ∂sky K none) ≤ Arith.height x := by
  classical
  rw [integral_sky none, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Embeddings.card, Arith.height_eq, NumberField.logHeight₁_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_add_of_le_of_nonneg _ (finsum_nonneg fun _ => Real.posLog_nonneg)
  rw [← Finset.sum_fiberwise _ InfinitePlace.mk]
  apply le_of_eq
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.posLog (v x)) (fun σ h => ?_),
    Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  rw [← (Finset.mem_filter.mp h).2]
  rfl

/-- Both tails of the logarithm of a nonzero entry, or zero
when applied to an identically zero entry. -/
theorem absolute_le (x : K) :
    (∫ σ : K →+* completedAt none, |Real.log ‖σ x‖| ∂sky K none) ≤ 2 * Arith.height x := by
  have h (σ : K →+* completedAt none) :
      |Real.log ‖σ x‖| = Real.posLog ‖σ x‖ + Real.posLog ‖σ x⁻¹‖ := by
    rw [Real.abs_log_eq_posLog_add_posLog_inv, map_inv₀, norm_inv]
  simp_rw [h]
  rw [integral_add Integrable.of_finite Integrable.of_finite, two_mul]
  have hi := positive_le x⁻¹
  rw [Arith.height_eq, Height.logHeight₁_inv, ← Arith.height_eq] at hi
  exact add_le_add (positive_le x) hi

variable {ι : Type} [Fintype ι] (x : ι → K) {T : ℝ}

/-- All the ordinary entries and nonzero minors pass the
same strict cutoff. -/
def ordinary (T : ℝ) : Set (K →+* completedAt none) :=
  {σ | ∀ i, |Real.log ‖σ (x i)‖| < T}

/-- Joint exceptional mass under the original law. No rank
or invertibility assertion is needed for this estimate. -/
theorem ordinary_mass (hT : 0 < T) :
    (sky K none).real (ordinary x T)ᶜ ≤ 2 * (∑ i, Arith.height (x i)) / T := by
  let f (σ : K →+* completedAt none) := ∑ i, |Real.log ‖σ (x i)‖|
  have hf (σ) : 0 ≤ f σ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hi : Integrable f (sky K none) := Integrable.of_finite
  have hs : (ordinary x T)ᶜ ⊆ {σ | T ≤ f σ} := by
    intro σ h
    change ¬ ∀ i, |Real.log ‖σ (x i)‖| < T at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (le_of_not_gt hi).trans
      (Finset.single_le_sum (f := fun i => |Real.log ‖σ (x i)‖|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  apply (measureReal_mono hs).trans
  apply (le_div_iff₀' hT).mpr
  refine (mul_meas_ge_le_integral_of_nonneg (.of_forall hf) hi T).trans ?_
  unfold f
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => absolute_le (x i)

end
end SectionConjecture.LogBound.RowTests
