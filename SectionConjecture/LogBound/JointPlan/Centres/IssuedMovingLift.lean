import SectionConjecture.LogBound.JointPlan.Centres.MovingReset
import SectionConjecture.LogBound.SeedEstimates.PlacedGrade

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre

open OAI.AlgebraicGeometry.ZilberPink Grid Transport
open OAI.NumberTheory.Transcendence PeriodBounds DigitWindows Groups
open Nonstandard ValuedLattice MarkedWires Active Realization MeasuredFlags
open ProbeProducts Matrix
open SeedEstimates.ArchSlice.Wire
open scoped Alphabet

attribute [local instance] group

variable {Z : Systems} {K : Region} {h d : ℕ}
  {R : Ingress Z K h d} {Ω : Type} (m : MarkedFibre R Ω) (ω : Ω)

/-- A lift for a finite moving frame, retaining the geometric data. -/
theorem issued_moving_lift (z : Smooth Z.moving.α) (hz : z.Regular) :
    ∃ x : Smooth Z.moving.α, x.Regular ∧ x.B = z.B ∧ x.F = z.F ∧
      (primalFrame K m.base.moving)⁻¹ * primalFrame K (m.mark ω).moving =
        reduceP K x.moveZ := by
  let A := (primalFrame K m.base.moving)⁻¹ * primalFrame K (m.mark ω).moving
  obtain ⟨g, hg⟩ := Letters.lift_level K ((reduceP K z.moveZ)⁻¹ * A)
  refine ⟨Letters.placed g z, Letters.placed_regular g z hz, rfl, rfl, ?_⟩
  rw [Letters.placed_move, map_mul, hg, _root_.mul_inv_cancel_left]

end SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre
