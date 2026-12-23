import SectionConjecture.LogBound.ReceiverCost.Mass

/-!
# Loss independent of the row estimates

Proposition 12.1 (`prop:two`), (12.3) and §23.8. Use
the actual inverse probability in the finite list and only apply
the upper estimate when choosing the asymptotic allowance.
-/

namespace SectionConjecture.LogBound.ReceiverCost

noncomputable section

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith
open scoped EmbeddingLaw
open Construction

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {K : Type} [Field K] [NumberField K] {L : ℝ}

/-- An observable condition before assigning any asymptotic bounds. -/
structure Event (μ : Measure X) where
  set : Set X
  measurable : MeasurableSet set
  pos : 0 < μ.real set

namespace Event

variable (E : Event μ)

/-- This cost is fixed when the experiment is defined, before
specifying an exponent loss in (12.3). -/
def loss := (μ.real E.set)⁻¹

/-- Cost of conditioning the original marginal. -/
theorem positive : 0 < E.loss := inv_pos.mpr E.pos

/-- The entire event has unit mass under its normalized law. -/
theorem normalize : E.loss * μ.real E.set = 1 := inv_mul_cancel₀ E.pos.ne'

/-- Count the union in the recorded fibre once. -/
def sheets : Sheets μ E.loss :=
  counted E.measurable E.positive.le E.normalize.ge

/-- The induced conditioning uses the original event itself. -/
theorem same : E.sheets.event = E.set := event _ _ _

/-- The unconditioned case, used for the ordinary arc law. -/
def whole (μ : Measure X) [IsProbabilityMeasure μ] : Event μ where
  set := Set.univ
  measurable := MeasurableSet.univ
  pos := by simp

/-- There is no sheet cost in this case. -/
theorem whole_loss [IsProbabilityMeasure μ] : (whole μ).loss = 1 := by
  simp [loss, whole]

/-- Extending the sample without changing its marginal does not
change the price of a condition on that marginal. -/
def pull {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {π : Y → X} (hπ : MeasurePreserving π ν μ) : Event ν where
  set := π ⁻¹' E.set
  measurable := E.measurable.preimage hπ.measurable
  pos := by
    rw [Measure.real, hπ.measure_preimage E.measurable.nullMeasurableSet]
    exact E.pos

/-- A finite count is valid after arbitrary further sampling
with the prescribed marginal. -/
theorem pull_loss {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {π : Y → X} (hπ : MeasurePreserving π ν μ) : (E.pull hπ).loss = E.loss := by
  simp only [pull, loss, Measure.real, hπ.measure_preimage E.measurable.nullMeasurableSet]

end Event

/-- Convert an unconditional lower bound for a counted proportion
to a single upper bound for the conditioning loss. -/
theorem Event.loss_le (E : Event μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a / b ≤ μ.real E.set) : E.loss ≤ b / a := by
  rw [Event.loss, inv_le_iff_one_le_mul₀ E.pos, div_mul_eq_mul_div, le_div_iff₀ ha, one_mul]
  exact (div_le_iff₀' hb).mp h

/-- The event is never null. -/
theorem Event.ne_zero (E : Event μ) : μ E.set ≠ 0 := by
  intro h
  have := E.pos
  simp [Measure.real, h] at this

/-- Probability on the requested event. -/
theorem Event.prob [IsFiniteMeasure μ] (E : Event μ) :
    IsProbabilityMeasure (ProbabilityTheory.cond μ E.set) :=
  ProbabilityTheory.cond_isProbabilityMeasure E.ne_zero

/-- Projection onto a marginal commutes with imposing a condition
on just that marginal. -/
theorem Event.conditional (E : Event μ) {Y : Type} [MeasurableSpace Y]
    {ν : Measure Y} {π : Y → X} (hπ : MeasurePreserving π ν μ) :
    MeasurePreserving π (ProbabilityTheory.cond ν (E.pull hπ).set)
      (ProbabilityTheory.cond μ E.set) := by
  refine ⟨hπ.measurable, ?_⟩
  simp only [ProbabilityTheory.cond, Event.pull,
    hπ.measure_preimage E.measurable.nullMeasurableSet,
    Measure.map_smul _ hπ.measurable.aemeasurable,
    ← Measure.restrict_map hπ.measurable E.measurable, hπ.map_eq]

end
end SectionConjecture.LogBound.ReceiverCost
