import SectionConjecture.LogBound.JointPlan.Work
import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.SmallMean

/-!
# Original moments on a finite mixture

Section 23.8, (23.1)–(23.3) and Lemma 22.4. Prices may
vary across the alternatives. In particular the trace estimate
need only hold on their average.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open OAI.NumberTheory.Transcendence.VolumeComparison
open MeasureTheory ProbabilityTheory JointPlan
open scoped ENNReal

variable {I X : Type} [Fintype I] [MeasurableSpace X]
  {μ : I → Measure X} {f : X → ℝ} {q : I → ℝ}

/-- Uniform average of the moment bounds for the alternatives.
Only this average is used, even when one alternative is expensive. -/
def mean (q : I → ℝ) : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, q i

/-- From individual bounds before conditioning to the original
law with its actual distribution on the alternatives. -/
theorem fund [Nonempty I] (h : ∀ i, Fund (μ i) f (q i)) :
    Fund (JointPlan.average μ) f (mean q) := by
  have hi (i : I) (_ : i ∈ Finset.univ) :
      Integrable f ((Fintype.card I : ℝ≥0∞)⁻¹ • μ i) :=
    (h i).integrable.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))
  unfold JointPlan.average
  refine ⟨?_, integrable_finsetSum_measure.mpr hi, ?_⟩
  · apply ae_iff.mpr
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.smul_apply, ae_iff.mp (h i).clean, smul_zero]
  · rw [integral_finsetSum_measure hi, mean, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h i).mean (by positivity)

end
end SectionConjecture.LogBound.RowLaws
