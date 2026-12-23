import SectionConjecture.LogBound.JointPlan.Marginal

/-!
# The original mixture before the auxiliary draws

Section 23.8, common arithmetic law. Retain the data drawn
before conditioning, the cloud parameters sampled by a kernel,
and the independent private angles as three distinct factors.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open Sampling Construction
attribute [local instance] Model.space Model.prob Model.aux Model.markov

open Flags.PhaseTests
variable {Ω Y T Z V : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace V]

/-- One law with an auxiliary draw and the independent angles. -/
abbrev extend (μ : Measure Ω) (K : Kernel Ω Y) (m : Measure T) :=
  (μ ⊗ₘ K).prod m

/-- Recover the original component law. -/
theorem extend_base (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Kernel Ω Y) [IsMarkovKernel K] (m : Measure T) [IsProbabilityMeasure m] :
    MeasurePreserving (Prod.fst ∘ Prod.fst) (extend μ K m) μ := by
  have h : MeasurePreserving Prod.fst (μ ⊗ₘ K) μ :=
    ⟨measurable_fst, Measure.fst_compProd μ K⟩
  exact h.comp measurePreserving_fst

/-- A finite uniform mixture of probability measures is a probability. -/
theorem average_prob {I : Type} [Fintype I] [Nonempty I]
    (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (average μ) := by
  rw [isProbabilityMeasure_iff, average, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)

/-- Conditioning the extended law on an event pulled back from the base
amounts to conditioning the base law before the two auxiliary draws. -/
theorem cond_extend (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Kernel Ω Y) [IsMarkovKernel K] (m : Measure T) [IsProbabilityMeasure m]
    {W : Set Ω} (hw : MeasurableSet W) :
    ProbabilityTheory.cond (extend μ K m) ((Prod.fst ∘ Prod.fst) ⁻¹' W) =
      extend (ProbabilityTheory.cond μ W) K m := by
  have hr : (μ.restrict W) ⊗ₘ K = (μ ⊗ₘ K).restrict (W ×ˢ Set.univ) := by
    rw [Measure.compProd, ← Kernel.restrict_const hw, Kernel.compProd_restrict_left]
    rfl
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
    (extend_base μ K m).measure_preimage hw.nullMeasurableSet]
  simp only [extend, Measure.compProd_smul_left, Measure.prod_smul_left, hr,
    Set.preimage_comp, ← Set.prod_univ, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem extend_average {I : Type} [Fintype I]
    (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (K : Kernel Ω Y) [IsMarkovKernel K] (m : Measure T) [IsProbabilityMeasure m] :
    (average fun i => extend (μ i) K m) = extend (average μ) K m := by
  simp only [average, extend, ← Measure.sum_fintype, Measure.compProd_sum_left,
    Measure.prod_sum_left, Measure.compProd_smul_left, Measure.prod_smul_left]

/-- Section 23.8, common arithmetic law, items 1 and 4.
Condition on the working event before extending by the kernel
and the private torus. Equivalently first extend each component,
then condition the full mixture once and forget its base.
For the proof use linearity in the left measure, integrate the
kernel over W, and use the marginal identity for the denominator.
The kernel may vary arbitrarily with the base point. -/
theorem extend_work {I : Type} [Fintype I] [Nonempty I]
    (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (K : Kernel Ω Y) [IsMarkovKernel K] (m : Measure T) [IsProbabilityMeasure m]
    {W : Set Ω} (hw : MeasurableSet W) :
    MeasurePreserving (Prod.map Prod.snd id)
      (ProbabilityTheory.cond (average fun i => extend (μ i) K m)
        ((Prod.fst ∘ Prod.fst) ⁻¹' W))
      ((K ∘ₘ ProbabilityTheory.cond (average μ) W).prod m) := by
  have := average_prob μ
  rw [extend_average, cond_extend _ _ _ hw]
  refine ⟨measurable_snd.prodMap measurable_id, ?_⟩
  rw [extend, ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
  exact congrArg (fun ν : Measure Y => ν.prod m) (Measure.snd_compProd _ _)

end
end SectionConjecture.LogBound.JointPlan
