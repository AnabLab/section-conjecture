import SectionConjecture.LogBound.SeedEstimates.RealizesOn
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# The unit of ordinary Laurent plans

Step 4 of #2721, trperiod 1129–1155. The unit uses one admissible unit
occurrence on the given desk.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport
open scoped LaurentSeries

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P}

/-- The single constant unit occurrence, with its own marked comparison. -/
def unitInput (D : Subtype P) : Input D.1.A (EmbeddingReturn D.1) :=
  ⟨_, _, _, .unit⟩

/-- Admissibility of the one actual occurrence suffices for the unit. -/
theorem Realizes.unit (D : Subtype P) (admitUnit : ok D (unitInput D)) :
    Realizes ok (Object.unit D) (ModuleFlag.jump 0) := by
  refine ⟨ModuleFlag.jump_good _, D, le_rfl, fun _ _ _ => ModuleFlag.jump 0, ?_⟩
  have e : (fun p : EmbeddingReturn D.1 => p.shot ((Object.unit D).atDesk (le_refl D))) =
      (fun _ => PointComparison.unit) := by
    funext p
    rw [Object.atDesk_unit, p.shot_unit]
  rw [e]
  refine ⟨Plan.fuel (unitInput D), ModuleFlag.jump 0, rfl, ?_, ?_⟩
  · change WeightAt (n := FI.of Unit) (fun _ : EmbeddingReturn D.1 => PointComparison.unit)
      (ModuleFlag.jump 0)
    intro p k
    rw [scale_jump]
    change (ModuleFlag.jump 0 : ModuleFlag ℂ Unit) k = (MHS.step Unit 0).W (-k)
    simp [ModuleFlag.jump, MHS.step, stepW]
  · intro s hs
    obtain rfl := List.mem_singleton.mp (show s ∈ [unitInput D] from hs)
    exact admitUnit

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
