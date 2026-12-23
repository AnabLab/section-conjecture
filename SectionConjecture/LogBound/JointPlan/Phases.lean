import SectionConjecture.LogBound.PhaseTests.Averages
import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Angle

/-!
# The common root cover and the boundary circle

Equation (21.1) on one marking, before averaging in
(21.4). Different projections of the same sample may be
correlated.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.Analysis.Harmonic
open Flags Flags.PhaseTests

/-- A projection of the common private angles at one marking.
The initial sampling phase need not be among the used slots. -/
structure Roots (d m : ℕ) where
  slot : Fin m ↪ Fin d
  wind : Fin m → ℕ+
  shift : Circle → Fin m → Circle
  measurable : Measurable shift

variable {d m : ℕ}

/-- The second coordinate is the boundary angle. Translation
of the first coordinates is allowed to depend on this angle. -/
def Roots.read (r : Roots d m) (x : UnitAddTorus (Fin d) × Circle) :
    (Fin m → Circle) × Circle :=
  (fun i => r.shift x.2 i * ((x.1 (r.slot i)).toCircle ^ (r.wind i : ℕ)), x.2)

/-- Section 21.3, (21.1), addendum Proposition `prop:markings`,
and §23.8, item 4. Projection from the common root cover preserves
the joint law with the boundary circle. Use [S] `hue_pow` for
the powers, Haar invariance for the conditional translation, and
the normalization of `AddCircle.toCircle` for the change of variables.
The claim concerns one projection at a time. -/
theorem Roots.preserves (r : Roots d m) :
    MeasurePreserving r.read ((law d).prod circleMeasure)
      ((hue (Fin m)).prod circleMeasure) := by
  sorry

end
end SectionConjecture.LogBound.JointPlan
