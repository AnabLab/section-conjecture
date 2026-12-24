import SectionConjecture.LogBound.ProductDisks.Book
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Excess

/-!
# Use the actual phase law for both factors

Addendum Propositions 15 and 16, erratum A-3. No independence
is required between terms evaluated on the common cover.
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

/-- Retain every private coordinate, with neither a translation
nor a winding beyond the identity. -/
def entire (d : ℕ) : Roots d d :=
  ⟨Function.Embedding.refl _, fun _ => 1, fun _ _ => 1, measurable_const⟩

/-- Recover the additive phases of the entire coordinate list. -/
def phases (z : Fin d → Circle) : UnitAddTorus (Fin d) :=
  fun i => (AddCircle.homeomorphCircle one_ne_zero).symm (z i)

/-- The coordinates recover the entire original point, including
all the private variables that do not enter this particular test. -/
theorem recover (x : UnitAddTorus (Fin d) × Circle) :
    Prod.map phases id ((entire d).read x) = x := by
  refine Prod.ext ?_ rfl
  funext i
  change (AddCircle.homeomorphCircle one_ne_zero).symm
    (1 * ((x.1 i).toCircle ^ (1 : ℕ))) = x.1 i
  rw [one_mul, pow_one, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact Homeomorph.symm_apply_apply _ _

/-- These recovered variables have the original joint angular
law. This includes the empty list. -/
theorem law_phases : MeasurePreserving phases (hue (Fin d)) (law d) := by
  have h : MeasurePreserving (AddCircle.homeomorphCircle one_ne_zero)
      AddCircle.haarAddCircle circleMeasure := by
    convert measurePreserving_toCircle using 1
    funext x
    exact AddCircle.homeomorphCircle_apply one_ne_zero x
  exact measurePreserving_pi _ _ fun _ =>
    MeasurePreserving.symm (AddCircle.homeomorphCircle one_ne_zero).toMeasurableEquiv h

/-- Adjoin the free boundary angle while preserving dependence
among all the private coordinates. -/
theorem law_angles :
    MeasurePreserving (Prod.map phases id) ((hue (Fin d)).prod circleMeasure)
      ((law d).prod circleMeasure) :=
  law_phases.prod (.id _)

end
end SectionConjecture.LogBound.BoundaryCosts
