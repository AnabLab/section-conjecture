import SectionConjecture.LogBound.ReceiverCost.LocalDraw

/-!
# Local observations before imposing any event

Section 23.8. Integrate over the original embeddings with a
fixed alternative. The comparison applies to the resulting
untagged distributions.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open MeasureTheory ProbabilityTheory

variable {X Y U : Type} {V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace U] [MeasurableSpace V] {μ : Measure X} {ν : Measure U}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : Kernel X Y} {L : Kernel U V} [IsMarkovKernel K] [IsMarkovKernel L]

/-- Integrate a conditional marginal at a marked embedding. -/
theorem project {f : X → U} (hf : MeasurePreserving f μ ν)
    {g : Y → V} (hg : Measurable g)
    (h : ∀ x, MeasurePreserving g (K x) (L (f x))) :
    MeasurePreserving (Prod.map f g) (μ ⊗ₘ K) (ν ⊗ₘ L) := by
  have hm := hf.measurable.prodMap hg
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm),
    Measure.compProd_apply hs, ← hf.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr fun x => ?_
  exact (h x).measure_preimage (hs.preimage measurable_prodMk_left).nullMeasurableSet

/-- Forget the alternative when testing a single original
moment. Here the kernel only depends on the embedding. -/
theorem forget {I : Type} [MeasurableSpace I] (i : I) :
    MeasurePreserving (fun x => (x.1.2, x.2))
      (((Measure.dirac i).prod μ) ⊗ₘ Kernel.prodMkLeft I K) (μ ⊗ₘ K) :=
  project measurePreserving_snd measurable_id (fun _ => MeasurePreserving.id _)

variable {Θ : Type} [MeasurableSpace Θ] (θ : Measure Θ) [IsProbabilityMeasure θ]

/-- Separate the angles from the joint law of embedding and
complex parameter. -/
theorem separate :
    MeasurePreserving (fun z => ((z.1, z.2.2), z.2.1))
      (μ ⊗ₘ (Kernel.const X θ ×ₖ K)) ((μ ⊗ₘ K).prod θ) := by
  have hm : Measurable (fun z : X × Θ × Y => ((z.1, z.2.2), z.2.1)) := by fun_prop
  refine ⟨hm, Measure.ext_prod fun {s t} hs ht => ?_⟩
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_prod,
    Measure.compProd_apply ((hs.prod ht).preimage hm), Measure.compProd_apply hs,
    mul_comm, ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr fun x => ?_
  rw [Kernel.prod_apply, Kernel.const_apply]
  rw [← Measure.prod_prod (μ := θ) (ν := K x)]
  congr 1
  ext y
  exact and_comm

/-- The complex original law at the indicated alternative has
the right unmarked distribution, with independent angles. -/
theorem arch {I : Type} [MeasurableSpace I] (i : I) :
    MeasurePreserving (fun z => ((z.1.2, z.2.2), z.2.1))
      (((Measure.dirac i).prod μ) ⊗ₘ (Kernel.const (I × X) θ ×ₖ Kernel.prodMkLeft I K))
      ((μ ⊗ₘ K).prod θ) := by
  refine (separate θ).comp (project measurePreserving_snd measurable_id ?_)
  intro x
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, Kernel.const_apply,
    Kernel.prodMkLeft_apply]
  exact MeasurePreserving.id _

end
end SectionConjecture.LogBound.RowLaws
