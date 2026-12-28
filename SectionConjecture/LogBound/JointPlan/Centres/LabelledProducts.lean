import SectionConjecture.LogBound.JointPlan.Centres.LabelRays

/-!
# Both full products and the five prescribed rays

Use the same radius as the issued products. The chart at each raw
label is chosen before restricting to the retained schedule, including
at labels that occur more than once. See trcal 114–189.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan
noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres

attribute [local instance] Frame.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {V : Flags.Survey} {sch : V.Schedule} {h d : ℕ}
  {N : ℕ} {vr : Grid.Rates}

namespace Frame

open ProbeProducts ProbeReadings ProbeReadings.FixedCharts

variable (f : Frame S h d) {Q : GridInputs.Input sch} (G : GridInputs.Layer Q N vr)
    (σ : ℕ → ℝ) {P : ℕ} {u : ℕ → ℕ}
    (hu : ∀ i, u i = sch.scale i ^ 2) (hP : P + 1 ≤ N)
    (hr : f.Ranged P Q.Z.U)

variable (width ε : ℝ) (t : ℕ)

local notation "D" => f.commonDiagram sch.scale width ε
local notation "K" => f.wires sch.scale width ε

/-- Measure both products at the radius used to issue the band,
including at lifts that will ultimately be discarded. Use the fixed
restriction maps on the original labels for all five readings. -/
def labelled : f.LayerDistances Q G width ε σ t where
  common := f.commonProduct G P u σ width ε
  arc := f.arcProduct G P u σ width ε
  rayF := point (Steps.F D) Q t
  rayE := point (Steps.E (D).r) Q t
  rayGraph := point (Steps.graph (D).r) Q t
  rayV := fun i ν => point (Steps.V D ν) Q t i
  rayH := point (Steps.H (K).a) Q t
  common_rep := pairedPoint_reps f.common width ε Q hu G hP f.good f.mainFlags
    (hr.marker.mono fun _ hi x hx j => (hi x hx j).1)
    (hr.flags.mono fun _ hi x hx => ⟨(hi x hx).1, (hi x hx).2.1⟩) σ
  arc_rep := pairedPoint_reps f.arc width ε Q hu G hP f.good f.arcFlags
    (hr.marker.mono fun _ hi x hx j => (hi x hx j).2)
    (hr.flags.mono fun _ hi x hx => ⟨(hi x hx).2.2.1, (hi x hx).2.2.2⟩) σ
  rays := transferred f Q width ε t

/-- The caps include both readings on every lift. -/
theorem labelled_caps :
    (f.labelled G σ hu hP hr width ε t).AllProductCaps :=
  .of_forall fun i x =>
    ⟨pairedPoint_caps f.common _ Q P G.sheet u σ i (f.mainFlags i x),
      pairedPoint_caps f.arc _ Q P G.sheet u σ i (f.arcFlags i x)⟩

end Frame
end
end SectionConjecture.LogBound.JointPlan
