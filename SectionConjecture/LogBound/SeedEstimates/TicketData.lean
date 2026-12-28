import SectionConjecture.LogBound.SeedEstimates.TransportedTicket
import SectionConjecture.LogBound.SeedEstimates.IssuedRows

/-!
# An issued ticket table before the observation

Trmark 189–220 and trchoice 348–425. The passage from the coordinate
type of a slot to that of its occupied bin precedes the new branch.
Retain the table of letters, the central frame and the same assignment
of copies throughout.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Matrix ArchSlice ArchSlice.Wire.Letters RootedSweep
open scoped Grid Alphabet

namespace ArchSlice

variable [Tangent.Current] {B : Type} [Fintype B]
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n N bound : ℕ}
    (F : ∀ b, FrameCover (ι b) N bound) (p : Plan R n)
    (ℓ : PrescribedBranch ℂ) (σ : qbar →+* ℂ)

/-- One central flag frame at issue time per occupied bin of this plan. -/
structure TicketTable where
  wire : ∀ b (g : Bin R b), Occupied p b g → Wire ⟨Groups.FI.of (ι b), g.r⟩ ℓ σ
  point : ∀ b g h, TablePoint (F b).G (wire b g h)
  ticket : ∀ b g h, Wire.Ticket (LetterTable.write (wire b g h) (point b g h).rows)

namespace TicketTable
variable {F p ℓ σ} (r : TicketTable F p ℓ σ)

abbrev rows : Family ι p ℓ σ :=
  rowFamily p (fun b g h => LetterTable.write (r.wire b g h) (r.point b g h).rows)
    (fun b g h => LetterTable.letters (r.wire b g h) (r.point b g h).rows)

def matrix (b) (g : Bin R b) (h : Occupied p b g) : GL (ι b) (Word g.r) :=
  (r.ticket b g h).matrix (LetterTable.program (r.wire b g h) (r.point b g h).rows)

def representative (b) (g : Bin R b) (h : Occupied p b g) : GL (ι b) ℤ_[2] :=
  (lift_level g.r (r.matrix b g h)).choose

omit [Tangent.Current] [Fintype B] in
theorem reduce_representative (b) (g : Bin R b) (h : Occupied p b g) :
    reduceP g.r (r.representative b g h) = r.matrix b g h :=
  (lift_level g.r (r.matrix b g h)).choose_spec

end TicketTable
end ArchSlice
end SectionConjecture.LogBound.SeedEstimates
