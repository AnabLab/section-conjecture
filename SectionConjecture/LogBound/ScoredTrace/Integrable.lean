import SectionConjecture.LogBound.TraceRows.Conditional

/-!
# Integrability from bounds on the marked slices

Lemma 22.4. The atlas is allowed to vary with the outer parameters.
-/

namespace SectionConjecture.LogBound.ScoredTrace

noncomputable section

open MeasureTheory Filter

/-- Uniform bounds on the conditional samples suffice. Only
the observed scalar has to be measurable. No joint choice of the
bounding geometric objects is needed. -/
theorem integrable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {μ : Measure X} {ν : Measure Y} {ρ : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {sample : X × Y → Ω}
    (h : MeasurePreserving sample (μ.prod ν) ρ) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f ρ) {C : ℝ}
    (hb : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ‖f (sample (x, y))‖ ≤ C) : Integrable f ρ := by
  apply (h.integrable_comp hf).mp
  have hm : AEStronglyMeasurable (f ∘ sample) (μ.prod ν) :=
    hf.comp_quasiMeasurePreserving h.quasiMeasurePreserving
  have eq := hm.ae_eq_mk
  apply (integrable_const C).mono' hm
  have he := Measure.ae_ae_of_ae_prod eq
  have hc : ∀ᵐ z ∂μ.prod ν, ‖hm.mk _ z‖ ≤ C := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hm.stronglyMeasurable_mk.measurable.norm measurable_const)).mpr ?_
    filter_upwards [hb, he] with x hx hy
    filter_upwards [hx, hy] with y hxy heq
    exact (congrArg norm heq).symm.trans_le hxy
  exact (eq.and hc).mono fun z hz => (congrArg norm hz.1).trans_le hz.2

end
end SectionConjecture.LogBound.ScoredTrace
