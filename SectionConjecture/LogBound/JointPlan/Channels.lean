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
  have hpush :
      (ν ⊗ₘ K).map (f ∘ Prod.snd) = ProbabilityTheory.cond μ E ⊗ₘ L := by
    ext s hs
    rw [Measure.map_apply (hf.comp measurable_snd) hs,
      Measure.compProd_apply ((hf.comp measurable_snd) hs), Measure.compProd_apply hs]
    calc
      _ = ∫⁻ x, L (π x) (Prod.mk (π x) ⁻¹' s) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hk] with x hx
        change K x (f ⁻¹' s) = L (π x) (Prod.mk (π x) ⁻¹' s)
        rw [← Measure.map_apply hf hs, hx.map_eq, Measure.map_apply measurable_prodMk_left hs]
      _ = _ := hπ.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)
  refine ⟨(hf.comp measurable_snd).prodMap measurable_id, ?_⟩
  change Measure.map (Prod.map (f ∘ Prod.snd) id) ((ν ⊗ₘ K).prod m) = _
  rw [← Measure.map_prod_map _ _ (hf.comp measurable_snd) measurable_id, hpush, Measure.map_id,
    cond_extend μ L m hE]

end
end SectionConjecture.LogBound.JointPlan
