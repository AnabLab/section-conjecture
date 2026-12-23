import SectionConjecture.LogBound.RowLaws.Entry

/-!
# Reading the selected alternative in each row

Proposition 12.1, Lemma 22.4 and §23.8. First use the
actual label on each original component, then average the
moment bounds over all alternatives.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open MeasureTheory ProbabilityTheory Filter JointPlan RowLaws
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags.PhaseTests

variable {I X Y T : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]
  (i : I) (μ : Measure X) [IsProbabilityMeasure μ]
  (K : Kernel (I × X) Y) [IsMarkovKernel K]
  (m : Measure T) [IsProbabilityMeasure m]

/-- The recorded alternative used by the row on an original
component is exactly the label of that component. -/
theorem labeled :
    ∀ᵐ z ∂extend ((Measure.dirac i).prod μ) K m, z.1.1.1 = i := by
  have h := (measurePreserving_fst (μ := Measure.dirac i) (ν := μ)).comp
    (extend_base ((Measure.dirac i).prod μ) K m)
  have he : ∀ᵐ j ∂Measure.dirac i, j = i := by simp
  exact h.quasiMeasurePreserving.tendsto_ae.eventually he

/-- The test itself may depend on the actual label. A bound
proved separately at that label gives exactly the required
moment before conditioning on any sheets. -/
theorem tagged {q : ℝ} (f : I → ((I × X) × Y) × T → ℝ)
    (h : Fund (extend ((Measure.dirac i).prod μ) K m) (f i) q) :
    Fund (extend ((Measure.dirac i).prod μ) K m) (fun z => f z.1.1.1 z) q := by
  have he : f i =ᵐ[extend ((Measure.dirac i).prod μ) K m] fun z => f z.1.1.1 z :=
    (labeled i μ K m).mono fun z hz => congrArg (fun j => f j z) hz.symm
  exact ⟨(h.clean.and he).mono fun _ hz => hz.1.trans_eq hz.2, h.integrable.congr he,
    (integral_congr_ae he).symm.trans_le h.mean⟩

end
end SectionConjecture.LogBound.PriceRows
