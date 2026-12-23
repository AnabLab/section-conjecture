import SectionConjecture.LogBound.RowLaws.Entry
import SectionConjecture.LogBound.ReceiverCost.Event

/-!
# The specialized upper row

Equation (23.3) (`eq:rp5`), §23.8 and the specialized positive arc row.
Only the numerical upper bound has to be charged. There is no
conditioning loss for a pointwise estimate.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open OAI.NumberTheory.Transcendence.VolumeComparison
open MeasureTheory ProbabilityTheory Filter Sampling JointPlan ReceiverCost
attribute [local instance] Model.space Model.aux Model.prob Model.markov
  JointPlan.Source.finite JointPlan.Source.inhabited JointPlan.Source.space
  JointPlan.Source.prob JointPlan.Source.markov
  Observation.space Observation.prob Observation.component

variable {B : Model} {b h : ℕ} (w : JointPlan.Source B b h)

/-- The unit observation with its unconditioned law. This is
used to register the pointwise upper estimate without requiring
measurability of any later specializations. -/
def unitChannel : Channel w where
  Z := Unit
  V := Unit
  μ _ := Measure.dirac ()
  K _ := Kernel.const Unit (Measure.dirac ())
  L := 1
  nonneg := zero_le_one
  cost _ := (Event.whole (Measure.dirac ())).loss
  price _ := Event.whole_loss.le
  sheets _ := (Event.whole (Measure.dirac ())).sheets
  π _ := ()
  marginal i := by
    rw [Event.same]
    refine ⟨measurable_const, ?_⟩
    simp [Measure.map_const, Event.whole]
  f _ := ((), ())
  measurable := measurable_const
  localLaw i := by
    refine Eventually.of_forall fun x => ⟨measurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, Kernel.const_apply, Measure.map_dirac]

variable {Z q : ℝ} (hZ : 0 ≤ Z) (hq : 0 ≤ q)

/-- The reported specialized cost is the fixed numerical upper
bound itself. Its law has no sheet loss. -/
def pointwise : Entry w where
  c := unitChannel w
  f _ := q
  integrable := integrable_const _
  positive := Eventually.of_forall fun _ => hq
  factor := Z
  scale := hZ

/-- This value can be used directly by the upper-row charge. -/
theorem pointwise_cost (z : B.Point b) :
    (pointwise w hZ hq).cost z = Z * q := rfl

/-- The constant upper bound from the arc law goes straight
into the arithmetic list. -/
theorem pointwise_rate {band : Scales.Band} {k u C : ℝ} (x : RowCost.Input band k u)
    (hr : RowTests.Estimate x C 1 (Z * q)) :
    (pointwise w hZ hq).Rate band k u C :=
  ⟨x, q, Fund.const hq, hr⟩

end
end SectionConjecture.LogBound.RowLaws
