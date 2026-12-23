import SectionConjecture.LogBound.SeedGrid.Seeds
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformVisibilityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Optimality
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Conjugation
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.PureClip

/-!
# Uniqueness in order on a saturated edge

[A, §F.8], for the grid in Appendix A and §23.8. First pass
from the two nested limits of the phase test to the macroscopic
squared distance. To obtain equality in order one needs more.
We use purity, the common lower endpoint and the finite gain
on the two edges.
-/

namespace SectionConjecture.LogBound.SeedGrid

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Filter Topology

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm} {I : Type} [Finite I]

/-- A vanishing error for the nested filter gives zero square
at the scale of the batch. No exchange of limits is involved. -/
theorem square (hK : B.Trace K) {x y : BandFamily B t I}
    (hx : x.Live) (hy : y.Live)
    (h : Faint (full B.U) (fun p => K.height p.1)
      (fun p => dist ((x p.1).rho p.2) ((y p.1).rho p.2))) :
    x.obj.full.sq y.obj.full = 0 := by
  rw [← hx.shows.full.sq_eq hy.shows.full]
  apply OAI.Analysis.Scale.negligible_iff.mpr
  have hl : B.deep.U.toFilter ≤ full B.U := by
    intro s hs
    exact (default : LimitStates.Inner α).via_limit B.U (eventually_curry_iff.mp hs)
  refine (h.mono_left hl).congr' (Eventually.of_forall fun p => ?_)
  change _ = √(B.weight p.1) * dist ((x p.1).rho p.2) ((y p.1).rho p.2)
  rw [hK.weight, Real.sqrt_inv, div_eq_inv_mul]

variable {m x y : FullBand B t I}

/-- Compute both increments in the lifted order. -/
theorem increments (h : Activation.Edge m x) :
    x.full.length - m.full.length = algebraMap ℝ _ t.width ∧
    m.full.sq x.full = algebraMap ℝ _ (t.width ^ 2) := by
  rw [FullBand.full_length_sub, FullBand.full_sq, h.length, h.sq,
    Batch.below_real, Batch.below_real]
  exact ⟨rfl, rfl⟩

/-- The lower endpoint of the edge is pure as well, by equality
in the chord bound. -/
theorem lower_pure (h : Activation.Edge m x) : m.full.PureOn t.l t.u := by
  have px := h.pure default
  rw [FullBand.fullIn_default] at px
  apply px.fall (FullBand.full_band m) (FullBand.full_le_full.mpr h.le)
  rw [(increments h).1, (increments h).2, map_pow, sq]
  exact le_rfl

/-- Above a common marker, purity turns the inequalities for
every strictly positive shift into the unshifted inequality. -/
theorem order (hx : Activation.Edge m x) (hy : Activation.Edge m y)
    (hz : x.full.sq y.full = 0) : x ≤ y := by
  have px := hx.pure default
  rw [FullBand.fullIn_default] at px
  exact FullBand.full_le_full.mp (px.le_of_local (lower_pure hx)
    (FullBand.full_le_full.mpr hx.le) (FullBand.full_le_full.mpr hy.le)
    (fun _ h => Obj.shift_le_of_sq_eq_zero hz h) ⟨_, (increments hx).1.le⟩)

/-- Uniqueness in macroscopic order for two solutions of the
same phase test with the indicated edge data. -/
theorem unique (hx : Activation.Edge m x) (hy : Activation.Edge m y)
    (hz : x.full.sq y.full = 0) : x = y :=
  le_antisymm (order hx hy hz) (order hy hx ((Obj.sq_comm ..).trans hz))

end
end SectionConjecture.LogBound.SeedGrid
