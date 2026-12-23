import SectionConjecture.LogBound.JointPlan.Locations

/-!
# Mass of the complex working event

Proposition 12.1 (`prop:two`) and §23.8. This bound applies
before any cloud or private-angle parameters are sampled and
can also be used after extending the component laws.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open MeasureTheory
open scoped ENNReal Classical

/-- Draw the alternative uniformly, keeping the data in the
same space at every choice. -/
def average {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : I → Measure Ω) : Measure Ω :=
  ∑ i, (Fintype.card I : ℝ≥0∞)⁻¹ • μ i

/-- Proposition 12.1 (`prop:two`), after (12.4), and §23.8.
Integrate the pointwise count of good alternatives over the
common embedding law. Compare each good set with the working
event via its own component. In particular the law conditioned
on this event exists even before the receiver rows are tested.
No independence between the event and the projection is needed. -/
theorem work_mass {I Ω Z : Type} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {π : Ω → Z} (hπ : ∀ i, MeasurePreserving π (μ i) ν)
    {W : Set Ω} (hW : MeasurableSet W)
    {G : I → Set Z} (hG : ∀ i, MeasurableSet (G i))
    (inside : ∀ i, ∀ᵐ x ∂μ i, π x ∈ G i → x ∈ W)
    {C : ℝ} (hc : 0 < C)
    (count : ∀ᵐ z ∂ν, (Fintype.card I : ℝ) ≤ C * Nat.card {i // z ∈ G i}) :
    (average μ W)⁻¹ ≤ ENNReal.ofReal C := by
  classical
  let f (i : I) : Z → ℝ≥0∞ := (G i).indicator 1
  have hf (i : I) : Measurable (f i) := measurable_one.indicator (hG i)
  have hcard (z : Z) : (Nat.card {i // z ∈ G i} : ℝ≥0∞) = ∑ i, f i z := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [f, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  have hcount : ∀ᵐ z ∂ν, (Fintype.card I : ℝ≥0∞) ≤ ENNReal.ofReal C * ∑ i, f i z :=
    count.mono fun z hz ↦ by
      simpa only [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_natCast, hcard] using
        ENNReal.ofReal_le_ofReal hz
  have hmass (i : I) : ν (G i) ≤ μ i W := by
    rw [← (hπ i).measure_preimage (hG i).nullMeasurableSet]
    exact measure_mono_ae (inside i)
  have hbound : (Fintype.card I : ℝ≥0∞) ≤ ENNReal.ofReal C * ∑ i, μ i W := by
    calc
      (Fintype.card I : ℝ≥0∞) = ∫⁻ _, (Fintype.card I : ℝ≥0∞) ∂ν := by simp
      _ ≤ ∫⁻ z, ENNReal.ofReal C * ∑ i, f i z ∂ν := lintegral_mono_ae hcount
      _ = ENNReal.ofReal C * ∑ i, ν (G i) := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ ↦ hf i),
          lintegral_finsetSum _ (fun i _ ↦ hf i)]
        simp only [f, lintegral_indicator_one (hG _)]
      _ ≤ ENNReal.ofReal C * ∑ i, μ i W := mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ ↦ hmass i)
  apply (ENNReal.inv_le_iff_le_mul (a := average μ W) (b := ENNReal.ofReal C)
    (fun h ↦ False.elim (ENNReal.ofReal_ne_top h)) (fun _ ↦ (ENNReal.ofReal_pos.mpr hc).ne')).mpr
  rw [average, ← Measure.sum_fintype, Measure.sum_apply _ hW, tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_assoc, mul_comm (∑ i, μ i W)]
  calc
    1 = (Fintype.card I : ℝ≥0∞)⁻¹ * Fintype.card I :=
      (ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)).symm
    _ ≤ _ := mul_le_mul' le_rfl hbound

end
end SectionConjecture.LogBound.JointPlan
