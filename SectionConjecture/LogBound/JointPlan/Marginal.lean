import SectionConjecture.LogBound.JointPlan.Locations
import SectionConjecture.LogBound.Construction.Arithmetic

/-!
# The price of observing one marginal of the common draw

Proposition 12.1 (`prop:two`) and §23.8. Keep the
uniform alternatives until after conditioning. The good
complex event can depend on both the embedding and the
chosen alternative.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open Sampling Construction
attribute [local instance] Model.space Model.prob Model.aux Model.markov

/-- Draw the alternative uniformly, keeping the data in the
same space at every choice. -/
def average {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : I → Measure Ω) : Measure Ω :=
  ∑ i, (Fintype.card I : ℝ≥0∞)⁻¹ • μ i

/-- The law of one cloud before and after the complex working
condition. At fixed alternative the receiver embeddings may already
be conditioned. The complex period coordinates have a common law. -/
structure Draw (B : Model) (b h : ℕ) where
  I : Type
  [finite : Fintype I]
  [inhabited : Nonempty I]
  Ω : Type
  [space : MeasurableSpace Ω]
  before : I → Measure Ω
  [prob : ∀ i, IsProbabilityMeasure (before i)]
  Z : Type
  [base : MeasurableSpace Z]
  law : Measure Z
  [complex : IsProbabilityMeasure law]
  embedding : Ω → Z
  marginal : ∀ i, MeasurePreserving embedding (before i) law
  q : ℕ
  D : ℕ
  large : 2 * (q + 1) ≤ D
  loc : Z → I → UnitAddTorus (Fin h)
  fibre : ∀ᵐ z ∂law, Fibre D (loc z)
  test : ∀ i, MeasurableSet {z | box q (loc z i)}
  work : Set Ω
  measurable : MeasurableSet work
  inside : ∀ i, ∀ᵐ x ∂before i, box q (loc (embedding x) i) → x ∈ work
  take : Ω → B.Point b
  after : MeasurePreserving take (ProbabilityTheory.cond (average before) work) (B.product b)

attribute [local instance] Draw.finite Draw.inhabited Draw.space Draw.prob Draw.base Draw.complex

variable {B : Model} {b h : ℕ} (w : Draw B b h)

/-- A single observation with its pre-conditioning component law.
All other coordinates, including the other requests, have already
been marginalized out. Use the full event for an ordinary component. -/
structure Observation (w : Draw B b h) where
  X : Type
  [space : MeasurableSpace X]
  see : B.Point b → X
  measurable : Measurable see
  law : Measure X
  [prob : IsProbabilityMeasure law]
  source : w.I → Measure X
  [component : ∀ i, IsProbabilityMeasure (source i)]
  original : average source = law
  L : ℝ
  nonneg : 0 ≤ L
  cost : w.I → ℝ
  price : ∀ i, cost i ≤ L
  sheets : ∀ i, Sheets (source i) (cost i)
  marginal : ∀ i, MeasurePreserving (see ∘ w.take) (w.before i)
    (ProbabilityTheory.cond (source i) (sheets i).event)

attribute [local instance] Observation.space Observation.prob Observation.component

/-- Proposition 12.1 (`prop:two`) and §23.8, common arithmetic
law. Integrate the box counts over the common complex law to
bound the inverse mass of the working event. In each component
drop the restriction to this event to bound the observed marginal,
then use weights equal to the prior times the box cost. This
must also work when the projection and the working event are
dependent. -/
theorem marginal (c : Observation w)
    (count : ∀ᵐ z ∂w.law,
      (Fintype.card w.I : ℝ) ≤ boxCost h w.q * Nat.card {i // box w.q (w.loc z i)}) :
    (B.product b).map c.see ≤ ∑ i, (ENNReal.ofReal (boxCost h w.q) *
      (Fintype.card w.I : ℝ≥0∞)⁻¹) • ProbabilityTheory.cond (c.source i) (c.sheets i).event := by
  sorry

/-- Each conditional law is charged for one recorded event and
one complex working condition. -/
def Observation.condition {w : Draw B b h} (c : Observation w) :
    Conditioning c.law ((B.product b).map c.see) (boxCost h w.q * c.L) where
  I := w.I
  source := c.source
  prior _ := (Fintype.card w.I : ℝ≥0∞)⁻¹
  weight _ := ENNReal.ofReal (boxCost h w.q) * (Fintype.card w.I : ℝ≥0∞)⁻¹
  cost := c.cost
  sheets := c.sheets
  original := c.original.le
  observed := JointPlan.marginal w c (w.fibre.mono fun _ hz =>
    box_count (hz.grid (lt_of_lt_of_le (by positivity) w.large)) w.large)
  allowance i := by
    rw [ENNReal.ofReal_mul (by unfold boxCost; positivity), mul_right_comm]
    gcongr
    exact c.price i

end
end SectionConjecture.LogBound.JointPlan
