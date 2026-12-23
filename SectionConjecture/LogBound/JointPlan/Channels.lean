import SectionConjecture.LogBound.JointPlan.Cloud

/-!
# The observation at one receiver

Proposition 12.1, §23.8 and [S], lines 4276–4339.
The observed kernel only has to have the right conditional
marginal at this one receiver. Other coordinates may use
the same embedding and auxiliary data.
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

/-- Section 23.8, common arithmetic law, and [S], lines
4276–4339. First sample the parameters jointly on the
conditional embedding law and project to one row. The result
has the law obtained by extending that row's original law
and imposing only the event on its embedding.
The variable z includes the alternative whenever needed.
Use the hypothesis on the kernel for the second coordinate,
then the pushforward by π. On the right, restriction to the
preimage of the event commutes with both extension steps. -/
theorem project_kernel {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    {K : Kernel Ω Y} [IsMarkovKernel K] {L : Kernel Z V} [IsMarkovKernel L]
    (m : Measure T) [IsProbabilityMeasure m]
    {E : Set Z} (hE : MeasurableSet E)
    {π : Ω → Z} (hπ : MeasurePreserving π ν (ProbabilityTheory.cond μ E))
    {f : Y → Z × V} (hf : Measurable f)
    (hk : ∀ᵐ x ∂ν, MeasurePreserving f (K x) ((L (π x)).map (Prod.mk (π x)))) :
    MeasurePreserving (Prod.map f id ∘ Prod.map Prod.snd id)
      (extend ν K m) (ProbabilityTheory.cond (extend μ L m) ((Prod.fst ∘ Prod.fst) ⁻¹' E)) := by
  sorry

end
end SectionConjecture.LogBound.JointPlan
