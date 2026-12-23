import SectionConjecture.LogBound.GridOrientations.Ledger
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.EdgeInterpolation
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceBoundsProofs

/-!
# The signs on a thermal sequence

[A, §G.7]. Apply coincidence on both boundaries using the
full-band lemmas and the uniform orbit bound.
-/

namespace SectionConjecture.LogBound.GridOrientations

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec

local instance : FullBandLaws := FullBandLaws.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Vec.Meter := Vec.Meter.holds

/-- Transversality, including the numerical coincidence bounds
on joint triples. -/
theorem transverse : Grid.Transverse := by
  let _ := Grid.GridTransversalityLaws.of_prerequisites ledger
    ThetaGates.CoincidenceEstimates.holds
  exact Grid.Transverse.of_prerequisites GridInputs.rates

/-- Signs of both kinds are available for every activated thermal
system and every cut. No additional choice of representatives is
needed after the cut. -/
theorem signs [Digit] (Z : ThermalSequence ℕ) (t : Therm) :
    Grid.Signs Vec.gauge Z.B Z.K t := by
  let _ : ∀ i, (Z.B.arena i).Spry := fun i => inferInstanceAs (Z.fuel i).A.Spry
  let _ := transverse
  exact (Grid.Transverse.main Z.trace Vec.Meter.canonical t).1

end
end SectionConjecture.LogBound.GridOrientations
