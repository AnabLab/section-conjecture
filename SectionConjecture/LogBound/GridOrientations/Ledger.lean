import SectionConjecture.LogBound.GridOrientations.Extra
import SectionConjecture.LogBound.GridOrientations.Moments
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Averaging

/-!
# Assembly of the full-band statements

[A, §§D.7, E.8]. This supplies the input to the transversality
argument in HodgeGrids/Proof/EdgeInterpolation.lean.
-/

namespace SectionConjecture.LogBound.GridOrientations

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Robust := FullBand.Robust.holds
local instance : FullBand.Nesting := FullBand.Nesting.holds

universe v

/-- All assertions of the full-band ledger in the pinned
FullBand/Restrictions.lean, including the uniform states and the
three types of averaging. -/
theorem ledger : FullBand.Ledger.{v} where
  core := inferInstance
  robust := inferInstance
  nesting := inferInstance
  intervals := FullBandLaws.lens
  steps := FullBandLaws.foot
  chord := FullBand.CalibrationTest.chord_holds
  disk := FullBand.CalibrationTest.disk_holds
  bary := FullBand.CalibrationTest.barycenter_holds
  momentPin := moments
  smith := inferInstance
  unscaled := unscaled
  extra := extra

end
end SectionConjecture.LogBound.GridOrientations
