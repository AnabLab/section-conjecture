import SectionConjecture.LogBound.Variation.Dyadic
import SectionConjecture.LogBound.RetainedTests.Fields
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalBatch
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Hodge
import OAI.NumberTheory.Transcendence.PeriodBounds.OriginalSpacesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
# Field coefficients on an arithmetic schedule

[A, G.9, G.12], Appendix A, Proposition A.1
(`prop:ucal`) and §23.8. With the pointwise speed estimates
the field budget is valid at every index. Only the convergence
of its coefficient uses the chosen ultrafilter.
-/

namespace SectionConjecture.LogBound.ScheduleFields

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec SurfaceMetric LimitStates Schanuel.MovingFlags
open Filter Topology
open scoped UpperHalfPlane
open Flags RetainedTests Variation

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}

local instance : Vec.Meter := Vec.Meter.holds

/-- One and the same grid at the original arithmetic scales.
The pointwise estimates refer to the representatives of this grid. -/
structure Frame (r : w.Schedule) (N : ℕ) where
  Z : ThermalSequence ℕ
  free : Z.U.toFilter ≤ atTop
  height (i) : Z.K.height i = ((r.scale i ^ 2 : ℕ) : ℝ)
  t : Therm
  W : Square Z.B t
  speed : ℕ → ℝ
  bond : Bond
  core : Grid.Core Vec.gauge Z.K N speed W
  all : Grid.All Z.K N speed bond W

namespace Frame

variable (F : Frame r N)

/-- The temperature inputs at every index have the required
pure spaces for the field estimate. -/
theorem spry (i : ℕ) : (F.Z.B.arena i).Spry :=
  inferInstanceAs (F.Z.fuel i).A.Spry

/-- The squared scale is already large everywhere, without
thinning the arithmetic experiment. -/
theorem one (i : ℕ) : 1 < F.Z.K.height i :=
  one_lt_two.trans_le (F.Z.large i)

/-- Positive logarithmic unit for the degree-normalized estimates. -/
theorem unit_pos (i : ℕ) : 0 < Real.log (F.Z.K.height i) / F.Z.K.height i :=
  div_pos (Real.log_pos (F.one i)) (zero_lt_one.trans (F.one i))

/-- Hodge fields with a common coefficient, independent of
the rank-bounded variation, cover, endpoints and digit band. -/
structure Budget (F : Frame r N) (d : ℕ) where
  C : ℝ
  pos : 0 < C
  e : ℕ → ℝ
  nonneg (i) : 0 ≤ e i
  small : Tendsto (fun i => e i / (Real.log (F.Z.K.height i) / F.Z.K.height i))
    F.Z.U (𝓝 0)
  fields (i) : FieldBudget N F.W d i (Real.exp (C * F.Z.K.height i)) (e i)

/-- The actual pointwise budget follows from G.12 and the
same witnesses for the two parts of the grid estimate. -/
theorem supply (d : ℕ) : Nonempty (Budget F d) := by
  let _ : ∀ i, (F.Z.B.arena i).Spry := F.spry
  obtain ⟨C, e, hc, hn, ht, hf⟩ := coefficients Vec.Meter.canonical
    ((Variation.inputs F.core).2 F.all fun i => (F.one i).le) d
  exact ⟨⟨C, hc, e, hn, ht, eventually_top.mp hf⟩⟩

end Frame

end
end SectionConjecture.LogBound.ScheduleFields
