import SectionConjecture.LogBound.BoundaryCosts.Charts
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MeanCost

/-!
# Moving phases of one register

[M], §K3.6 and addendum Proposition 15. Use the common
private coordinates of the markings with their actual powers
and the translations depending on the sampling angle.
-/

namespace SectionConjecture.LogBound.BoundaryCosts

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks

local instance : InterpolationSystem := recovery.sky

variable {r : Regime} {d P : ℕ} {k ε : ℝ}

variable {m : ℕ} (v : Roots d m) (j : Fin m)

/-- Combine the original sampling angle with the specified
translated and wound private coordinate at one marking. -/
def angles (x : UnitAddTorus (Fin d) × Circle) :=
  pair x.2 ((v.read x).1 j)

/-- The original sampling angle is unchanged by every private
rotation. -/
theorem angles_true (x : UnitAddTorus (Fin d) × Circle) :
    angles v j x true = x.2 := rfl

/-- The joint law of the two actual inputs for one slot. This
imposes no independence between slots or between different
markings of a slot. -/
theorem law_pair :
    MeasurePreserving (angles v j) ((law d).prod circleMeasure) (hue Bool) := by
  have hp : MeasurePreserving (Function.eval j) (hue (Fin m)) circleMeasure :=
    measurePreserving_eval (fun _ => circleMeasure) j
  exact pair_preserves.comp (Measure.measurePreserving_swap.comp
    ((hp.prod (MeasurePreserving.id circleMeasure)).comp v.preserves))

/-- Use the estimate with its own two-dimensional law at the
retained scale. -/
theorem pull {f : Torus → ℝ} {a : ℝ} (h : Excess (hue Bool) f a ε) :
    Excess ((law d).prod circleMeasure) (fun x => f (angles v j x)) a ε :=
  h.pull (law_pair v j)

end
end SectionConjecture.LogBound.BoundaryCosts
