import SectionConjecture.LogBound.Trace.Law
import SectionConjecture.LogBound.JointPlan.Cloud

/-!
# The uniform fibre in the original complex law

Proposition 12.1 and Lemma 22.4. Reindex the full fibre at
a fixed embedding without using any conditional independence
of the working event.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open MeasureTheory Filter Set Trace

open JointPlan
open scoped ENNReal Classical

variable {I X Ω : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace X] [MeasurableSpace Ω]

/-- Choose a label uniformly from the original list. -/
def tags (I : Type) [Fintype I] [MeasurableSpace I] :=
  JointPlan.average (fun i : I => Measure.dirac i)

/-- This distribution is a probability on every nonempty list. -/
instance tags_prob [Nonempty I] : IsProbabilityMeasure (tags I) := average_prob _

/-- Uniform probability gives the same weight to every singleton. -/
theorem tag_mass (i : I) : tags I {i} = (Fintype.card I : ℝ≥0∞)⁻¹ := by
  simp [tags, JointPlan.average, Measure.finsetSum_apply, Set.indicator_apply]

/-- Any fixed enumeration, possibly chosen at the current
embedding, gives the full trace fibre with no weight change. -/
theorem full_fibre {g m : ℕ} (e : I ≃ Index g m) :
    MeasurePreserving e (tags I) (Trace.fibre g m) := by
  have he := measurable_of_finite e
  refine ⟨he, Measure.ext_of_singleton fun i => ?_⟩
  rw [Measure.map_apply he (measurableSet_singleton _),
    show e ⁻¹' {i} = {e.symm i} by ext; exact e.eq_symm_apply.symm,
    tag_mass, Fintype.card_congr e]
  simp [Trace.fibre, ProbabilityTheory.cond, Measure.count_apply_finite _ Set.finite_univ]

/-- Replace the mixture by an independent label and the data
common to all alternatives. This is done before conditioning. -/
theorem mix {μ : Measure X} [IsProbabilityMeasure μ] {ν : I → Measure Ω}
    {F : I × X → Ω} (hF : Measurable F)
    (h : ∀ i, MeasurePreserving (fun x => F (i, x)) μ (ν i)) :
    MeasurePreserving F ((tags I).prod μ) (JointPlan.average ν) := by
  refine ⟨hF, ?_⟩
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), tags, JointPlan.average,
    lintegral_finsetSum_measure, JointPlan.average, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, Measure.smul_apply]
  exact congrArg (fun r => (Fintype.card I : ℝ≥0∞)⁻¹ • r)
    ((h i).measure_preimage hs.nullMeasurableSet)

/-- A fixed label bijection and a uniform perturbation give the
full product law. The bijection need not be constant as other
complex data vary. -/
theorem full_law [Nonempty I] {g m : ℕ} (e : I ≃ Index g m)
    {μ : Measure X} [IsProbabilityMeasure μ] {Δ : X → Fin g → ℝ}
    (hΔ : MeasurePreserving Δ μ (Trace.angular g)) :
    MeasurePreserving (Prod.map e Δ) ((tags I).prod μ) (Trace.law g m) :=
  (full_fibre e).prod hΔ

end
end SectionConjecture.LogBound.TraceRows
