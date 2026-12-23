import SectionConjecture.LogBound.TraceRows.Labels
import SectionConjecture.LogBound.PriceRows.Tagged
import SectionConjecture.LogBound.RowLaws.Projection

/-!
# Separate the uniform label from the rest of the complex observation

Section 23.8, Lemma 22.4. This rearrangement is for the
original complex law, before imposing the working event.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open MeasureTheory ProbabilityTheory Filter JointPlan RowLaws

variable {I X Y Θ T : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Θ] [MeasurableSpace T]
  (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]
  (θ : Measure Θ) [IsProbabilityMeasure θ] (m : Measure T) [IsProbabilityMeasure m]

/-- Reinsert the fixed alternative at the observed embedding. -/
def pack (z : I × (X × Y) × Θ × T) : ((I × X) × Θ × Y) × T :=
  (((z.1, z.2.1.1), z.2.2.1, z.2.1.2), z.2.2.2)

/-- The full original law at one alternative is also obtained
by sampling the price first and the angles independently. -/
theorem pack_label (i : I) :
    MeasurePreserving (fun z => pack (i, z)) ((μ ⊗ₘ K).prod (θ.prod m))
      (extend ((Measure.dirac i).prod μ)
        (Kernel.const _ θ ×ₖ Kernel.prodMkLeft I K) m) := by
  have he := PriceRows.labeled i μ (Kernel.const _ θ ×ₖ Kernel.prodMkLeft I K) m
  have hp := (measurePreserving_prodAssoc _ _ _).comp
    ((RowLaws.arch (μ := μ) (K := K) θ i).prod (MeasurePreserving.id m))
  have hm : Measurable (fun z : (X × Y) × Θ × T => pack (i, z)) := by
    unfold pack
    fun_prop
  refine ⟨hm, ?_⟩
  rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact he.mono fun z hz => by
    change (((i, z.1.1.2), z.1.2.1, z.1.2.2), z.2) = z
    rw [← hz]

/-- The unconditioned original law is the uniform mixture with
a common complex draw. -/
theorem pack_law [Fintype I] :
    MeasurePreserving (pack (I := I))
      ((tags I).prod ((μ ⊗ₘ K).prod (θ.prod m)))
      (average fun i : I => extend ((Measure.dirac i).prod μ)
        (Kernel.const _ θ ×ₖ Kernel.prodMkLeft I K) m) :=
  mix (by unfold pack; fun_prop) (pack_label μ K θ m)

variable {V D : Type} [MeasurableSpace V] [MeasurableSpace D]
  {γ : Measure V} [IsProbabilityMeasure γ] {δ : Measure D} [IsProbabilityMeasure δ]
  [Fintype I]

omit [MeasurableSingletonClass I] [IsProbabilityMeasure θ] [IsProbabilityMeasure m] in
/-- Set the label and the designated perturbation slots aside
for the inner integral. -/
theorem rearrange (ν : Measure X) [IsProbabilityMeasure ν] {f : V × D → Θ × T}
    (hf : MeasurePreserving f (γ.prod δ) (θ.prod m)) :
    MeasurePreserving
      (fun z => (z.2.1, z.1.1, f (z.1.2, z.2.2)))
      ((ν.prod γ).prod ((tags I).prod δ))
      ((tags I).prod (ν.prod (θ.prod m))) := by
  have ha := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (ν.prod γ) (tags I) δ)
  have hb := ((Measure.measurePreserving_swap (μ := ν.prod γ) (ν := tags I)).prod
    (MeasurePreserving.id δ)).comp ha
  have hc := (measurePreserving_prodAssoc (tags I) (ν.prod γ) δ).comp hb
  have hd := ((MeasurePreserving.id ν).prod hf).comp (measurePreserving_prodAssoc ν γ δ)
  exact ((MeasurePreserving.id (tags I)).prod hd).comp hc

/-- Full distribution on the actual observations, with the two
inner coordinates adjacent as required for the trace estimate. -/
theorem decompose {f : V × D → Θ × T}
    (hf : MeasurePreserving f (γ.prod δ) (θ.prod m)) :
    MeasurePreserving (fun z => pack (z.2.1, z.1.1, f (z.1.2, z.2.2)))
      (((μ ⊗ₘ K).prod γ).prod ((tags I).prod δ))
      (average fun i : I => extend ((Measure.dirac i).prod μ)
        (Kernel.const _ θ ×ₖ Kernel.prodMkLeft I K) m) :=
  (pack_law μ K θ m).comp (rearrange θ m _ hf)

end
end SectionConjecture.LogBound.TraceRows
