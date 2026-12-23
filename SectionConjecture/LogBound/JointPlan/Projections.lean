import SectionConjecture.LogBound.JointPlan.Channels
import SectionConjecture.LogBound.JointPlan.Sources

/-!
# Testing the receiver after projection

Proposition 12.1 and §23.8. Retain the whole list of marked
lifts at the receiver. Both the event and its counted lower
bound survive on the original parameter and angle law.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open Sampling Construction
attribute [local instance] Model.space Model.prob Model.aux Model.markov

open Flags
attribute [local instance] Source.finite Source.inhabited Source.space Source.prob
  Source.base Source.complex Source.markov
attribute [local instance] Sheets.group Sheets.finite Sheets.records
variable {B : Model} {b h : ℕ} {w : Source B b h}

/-- Pull back a counted system of sheets along a probability
preserving projection. -/
def pullSheets {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {π : Y → X} {L : ℝ}
    (h : MeasurePreserving π ν μ) (s : Sheets μ L) : Sheets ν L where
  H := s.H
  Z := s.Z
  record := s.record
  stable := s.stable
  hit := s.hit
  lift i := π ⁻¹' s.lift i
  measurable i := (s.measurable i).preimage h.measurable
  disjoint _ _ hij := Disjoint.preimage π (s.disjoint hij)
  a := s.a
  nonneg := s.nonneg
  lower i := by
    rw [Measure.real, h.measure_preimage (s.measurable i).nullMeasurableSet]
    exact s.lower i
  cost := s.cost
  enough := s.enough

/-- The same mark is prescribed after adding the auxiliary coordinates. -/
theorem pullSheets_event {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {π : Y → X} {L : ℝ}
    (h : MeasurePreserving π ν μ) (s : Sheets μ L) :
    (pullSheets h s).event = π ⁻¹' s.event := by
  rw [Sheets.event, Sheets.event, Set.preimage_iUnion]
  rfl

/-- Data at one receiver before adding its parameter and the angles.
The original law and the local kernel may depend on the alternative.
An ordinary observation uses the whole embedding space as its event. -/
structure Channel (w : Source B b h) where
  Z : Type
  [base : MeasurableSpace Z]
  V : Type
  [aux : MeasurableSpace V]
  μ : w.I → Measure Z
  [prob : ∀ i, IsProbabilityMeasure (μ i)]
  K : w.I → Kernel Z V
  [markov : ∀ i, IsMarkovKernel (K i)]
  L : ℝ
  nonneg : 0 ≤ L
  cost : w.I → ℝ
  price : ∀ i, cost i ≤ L
  sheets : ∀ i, Sheets (μ i) (cost i)
  π : w.Ω → Z
  marginal : ∀ i, MeasurePreserving π (w.before i)
    (ProbabilityTheory.cond (μ i) (sheets i).event)
  f : B.Ω × B.Y b → Z × V
  measurable : Measurable f
  localLaw : ∀ i, ∀ᵐ x ∂w.before i, MeasurePreserving f (w.aux x)
    ((K i (π x)).map (Prod.mk (π x)))

attribute [local instance] Channel.base Channel.aux Channel.prob Channel.markov

/-- Recover the observation under the original law. The auxiliary
data do not change the cost at the receiver. -/
def Channel.observe (c : Channel w) : Observation w.draw where
  X := (c.Z × c.V) × UnitAddTorus (Fin B.d)
  see := Prod.map c.f id
  measurable := c.measurable.prodMap measurable_id
  law := average fun i => extend (c.μ i) (c.K i) (PhaseTests.law B.d)
  prob := average_prob _
  source i := extend (c.μ i) (c.K i) (PhaseTests.law B.d)
  component := fun (i : w.I) => by infer_instance
  original := rfl
  L := c.L
  nonneg := c.nonneg
  cost := c.cost
  price := c.price
  sheets := fun (i : w.I) =>
    pullSheets (extend_base (c.μ i) (c.K i) (PhaseTests.law B.d)) (c.sheets i)
  marginal := fun (i : w.I) => by
    have hm : MeasurableSet (c.sheets i).event :=
      MeasurableSet.iUnion fun a => (c.sheets i).measurable a.val
    rw [pullSheets_event]
    exact project_kernel (PhaseTests.law B.d) hm (c.marginal i) c.measurable (c.localLaw i)

end
end SectionConjecture.LogBound.JointPlan
