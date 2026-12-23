import SectionConjecture.LogBound.ReceiverCost.LocalDraw

/-!
# Keeping the full embeddings fixed through the cloud limit

Section 23.8, Lemma 23.2. The shared phase can include the
whole tuple of embeddings. At every index first sample this
parameter, then the thermal variables conditional on it.
-/

namespace SectionConjecture.LogBound.PeriodBoxes

noncomputable section

open MeasureTheory ProbabilityTheory

variable {Θ Ω Y : Type} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace Y]
  (θ : Measure Θ) [IsProbabilityMeasure θ] (κ : Kernel Ω Y) [IsMarkovKernel κ]

/-- Store the full original point with the ordinary angles,
leaving just the cloud variables at the right. -/
abbrev shared :=
  (LocalDraw.sample θ κ).map
    (MeasurableEquiv.prodAssoc.symm : Θ × Ω × Y ≃ᵐ (Θ × Ω) × Y)

/-- The original data can be held fixed as the cloud index
varies. This strengthens the use of finite labels in §23.8. -/
theorem shared_law (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (shared θ κ) ∘ₘ μ = (θ.prod μ) ⊗ₘ Kernel.prodMkLeft Θ κ := by
  have he : Kernel.const Θ (μ ⊗ₘ κ) = Kernel.const Θ μ ⊗ₖ Kernel.prodMkLeft Θ κ := by
    ext1 y
    rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft,
      Kernel.const_apply, Kernel.const_apply]
  rw [shared, ← Measure.map_comp _ _ (by fun_prop), LocalDraw.sample_law, he,
    Measure.compProd_assoc, Measure.compProd_const]

omit [IsProbabilityMeasure θ] [IsMarkovKernel κ] in
/-- Any individual projection on a draw can be read on the
same data rearranged with shared embeddings. -/
theorem shared_project (x : Ω) {V : Type} [MeasurableSpace V]
    {ν : Measure V} {π : Θ × Ω × Y → V}
    (hp : MeasurePreserving π (LocalDraw.sample θ κ x) ν) :
    MeasurePreserving (π ∘ MeasurableEquiv.prodAssoc) (shared θ κ x) ν := by
  refine ⟨hp.measurable.comp (by fun_prop), ?_⟩
  rw [shared, Kernel.map_apply _ (by fun_prop),
    Measure.map_map (hp.measurable.comp (by fun_prop)) (by fun_prop)]
  exact hp.map_eq

end
end SectionConjecture.LogBound.PeriodBoxes
