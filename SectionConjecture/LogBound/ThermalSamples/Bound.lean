import SectionConjecture.LogBound.JointPlan.Projections
import SectionConjecture.LogBound.Sampling.Templates

/-!
# Testing one marginal before drawing the private angle

Section 23.8 and Proposition 12.1. Conditioning may couple
the embedding, the thermal prices and the other observed data.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory Sampling JointPlan Construction
open Flags Flags.PhaseTests
open scoped ENNReal Topology
attribute [local instance] Model.space Model.aux Model.prob Model.markov
  Draw.finite Draw.inhabited Observation.space

variable {B : Model} {b h : ℕ} {w : Draw B b h}
  {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Testing a common marginal of the different alternative
laws costs nothing when passing to their uniform mixture. -/
theorem mixture (c : Observation w) {p : c.X → Y}
    (hp : ∀ i, MeasurePreserving p (c.source i) μ) {s : Set Y} (hs : MeasurableSet s) :
    c.law (p ⁻¹' s) = μ s := by
  rw [← c.original, JointPlan.average, Measure.finsetSum_apply]
  have he (i : w.I) :
      ((Fintype.card w.I : ℝ≥0∞)⁻¹ • c.source i) (p ⁻¹' s) =
        (Fintype.card w.I : ℝ≥0∞)⁻¹ * μ s := by
    rw [Measure.smul_apply, smul_eq_mul, (hp i).measure_preimage hs.nullMeasurableSet]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

/-- Bound failure of a template on the original cloud space
before adding the private rotation. Only the fixed working-box
and single-channel conditioning losses enter. -/
theorem cost (c : Observation w) {p : c.X → Y}
    (hp : ∀ i, MeasurePreserving p (c.source i) μ)
    {f : B.Ω × B.Y b → Y} (hf : Measurable f)
    (he : ∀ x, p (c.see x) = f x.1) {s : Set Y} (hs : MeasurableSet s) :
    (B.μ ⊗ₘ B.κ b) (f ⁻¹' s) ≤ ENNReal.ofReal (boxCost h w.q * c.L) * μ s := by
  have hm := (hp (Classical.arbitrary w.I)).measurable
  have h : MeasurePreserving Prod.fst (B.product b) (B.μ ⊗ₘ B.κ b) :=
    measurePreserving_fst
  have hq : c.see ⁻¹' (p ⁻¹' s) = Prod.fst ⁻¹' (f ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, he]
  have hle := Measure.le_iff.mp c.condition.dominates (p ⁻¹' s) (hs.preimage hm)
  rw [Measure.map_apply c.measurable (hs.preimage hm), hq,
    h.measure_preimage (hs.preimage hf).nullMeasurableSet, Measure.smul_apply, smul_eq_mul,
    mixture c hp hs] at hle
  exact hle

end
end SectionConjecture.LogBound.ThermalSamples
