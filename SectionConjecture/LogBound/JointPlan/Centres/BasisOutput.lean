import SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
import SectionConjecture.LogBound.JointPlan.Centres.Retention

/-!
# Reserving the algebraic basis coordinate on each lift

Proof-Bands §4 and pocode 135–176. The finite identity needs the
basis input in the output alphabet, in addition to the six variables
for time, base, ramp, denominator, shutter and factorial. Enlarge
the output before taking the reference ranks and the two locations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence.Groups

variable {S : MarkedWires.Shape} {h R : ℕ} {e : Even h} {v : Place}

/-- Output columns play no role in either the equations or the
substitution into the arc. -/
def LiftChart.withOutput (a : LiftChart S h R v) (O : FI) :
    LiftChart { S with output := O } h R v where
  pointVariables := a.pointVariables
  equationGenerators := a.equationGenerators
  torusAndLie := a.torusAndLie
  ordinary := a.ordinary
  generators := a.generators
  vanish := a.vanish
  equationColumns := a.equationColumns
  inputColumns := a.inputColumns
  displacement := a.displacement
  displacement_zero := a.displacement_zero
  smoothVariables := a.smoothVariables
  smoothSystem := a.smoothSystem
  smoothCentre := a.smoothCentre
  smoothAt := a.smoothAt
  change := a.change

namespace LiftGeometry

variable (a : LiftGeometry S e R v)

/-- The basis letter goes after the point letters. Time remains
the first of the last six variables. -/
def withBasis :
    LiftGeometry { S with output :=
        FixedColumns.output (FactorialColumns.withBasis a.chart.pointVariables) R } e R v where
  chart := a.chart.withOutput _
  marking := a.marking
  outputVariables := FactorialColumns.outputSpace a.chart.pointVariables
  outputCoordinates := FactorialColumns.coordinates a.chart.pointVariables
  outputColumns := Equiv.refl _

theorem withBasis_omitted (d : ℕ) : a.withBasis.omitted d = a.omitted d := rfl

theorem withBasis_read {B : Scales.Band} {u : ℝ} (h : a.chart.ReadOrdinary B u) :
    a.withBasis.chart.ReadOrdinary B u := h

theorem withBasis_time : a.withBasis.outputCoordinates (.inr ()) = .inr 0 := rfl

theorem withBasis_coordinate (i : a.chart.pointVariables.α) :
    a.withBasis.outputCoordinates (.inl i) = .inl (.inl i) := rfl

end LiftGeometry
end
end SectionConjecture.LogBound.JointPlan.Centres
