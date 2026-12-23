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
  sorry

end
end SectionConjecture.LogBound.JointPlan
