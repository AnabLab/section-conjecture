import SectionConjecture.LogBound.SeedEstimates.OpeningTicket
import SectionConjecture.LogBound.SeedEstimates.TurnFrames

/-!
# One measured seat in the graph and at the crossing

Trmark 194–212 and 370–395. Fix the opening over the original
sheet and the turn at the expansion point. Retain these choices
when the observation is continued along the passive displacement.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Availability Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open RootedSweep GeneratingLine ArchSlice MarkedCharts HallFrames CuspLine RoomCap
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting TraceCharts DiagramBounds MovingGates
open HodgeBounds.PuiseuxBounds (Room)
open scoped Grid Alphabet

local instance seatReturnDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {H : Hall}

/-- The three matrices are parameters shared with the graph at
the selected grade. The turn uses this occurrence's own shot. -/
structure SeatReturn (d : SectionPorts H F.O) (q : EmbeddingReturn H)
    (σ₀ : qbar →+* ℂ) (a : TablePoint F.G w)
    (issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows))
    (shot : EmbeddingReturn H → PointComparison I) (U B G : GL I ℤ_[2]) where
  room : Room w.S.c w.M.F w.M.e
  δ : room.E →+* qbar
  overRoom : room.Over w.M.q δ
  raw : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)
  openOn : d.OpeningOn (F := F) a q.x σ₀ room δ overRoom raw issued B G
  z : EmbeddingReturn H
  P : ℤ → GL I ℤ_[2]
  tr : Motion.liftTurn (F.A.tr (d.route q)) = (shot q).move 0
  showing : Motion.Shows shot 1 z q P
  zero : U = P 0

variable {d : SectionPorts H F.O} {q : EmbeddingReturn H}
    {σ₀ : qbar →+* ℂ} {a : TablePoint F.G w}
    {issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)}
    {shot : EmbeddingReturn H → PointComparison I} {U B G : GL I ℤ_[2]}
    (s : SeatReturn (F := F) d q σ₀ a issued shot U B G)

include s in
/-- The parameter read on the page is the integral turn of this
same return. -/
theorem SeatReturn.at_zero : Motion.liftTurn U = (shot q).move 0 := by
  rw [s.zero, (s.showing 0).1]
  simp [Motion.read, Motion.frame]

/-- Recover the full reset used by the registered crossing. -/
theorem SeatReturn.crossing :
    d.OpeningTicket (F := F) a q.x σ₀ issued B G ∧
      U * (G * B)⁻¹ = s.P 0 * (G * B)⁻¹ :=
  ⟨s.openOn.ticket, congrArg (fun Q => Q * (G * B)⁻¹) s.zero⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
