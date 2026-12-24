import SectionConjecture.LogBound.PriceRows.Coordinates

/-!
# Keep the actual complex price and embedding

Section 23.8. Projection uses the original arithmetic laws
before the joint working condition.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open MeasureTheory ProbabilityTheory Filter JointPlan RowLaws
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic ENNReal Topology
open Flags.PhaseTests

attribute [local instance] Parameters.finite infinity_markov place_markov

variable (v : Parameters) {I : Type} [MeasurableSpace I]
    (R : Roof qbar Set.univ) (b : ℕ)

/-- Keep the embedding and the actual price above it. -/
def prices (z : PriceRows.Arch v b I) : JointSampling.Arch × Warm none (tick b) :=
  (z.1.1.2, decode _ z.1.2.2)

/-- The original joint distribution as a marginal for *each*
alternative. Both sets of angles can be forgotten. -/
theorem law (i : I) :
    MeasurePreserving (prices v b)
      (PriceRows.archLaw v R b i) ((R.sheet _ (tick_pos b)).joint none trivial) := by
  let K := (R.sheet _ (tick_pos b)).law none trivial
  have hK : IsMarkovKernel K := Sheet.markov _ _ _
  have hμ : IsProbabilityMeasure (sky qbar none) :=
    instIsProbabilityMeasureRingHomCompletedAtSky _
  have h := RowLaws.complex i (sky qbar none) (Flags.PhaseTests.law v.privateDim)
    (Flags.PhaseTests.law v.ordinary) (encode K) (MeasurePreserving.id _)
  exact (RowLaws.joint K (sky qbar none)).comp (measurePreserving_fst.comp h)

end
end SectionConjecture.LogBound.ThermalSamples
