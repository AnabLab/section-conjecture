import SectionConjecture.LogBound.SeedEstimates.TicketData
import SectionConjecture.LogBound.PriceChange.OrdinaryReading

/-!
# Reading an issued table at the observed branch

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

namespace RootedSweep

variable {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨Groups.FI.of I, K⟩ ℓ σ} (a : TablePoint F.G w)
    (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = ℓ.d)
    (W : w.A → ℝ) (hW : ∀ t, W (w.axis t) = ℓ'.S t) (phase : w.A → Circle)

/-- Keep the same column positions, tower level and original base. -/
def TablePoint.reread :
    TablePoint F.G (w.reread ℓ' σ' hd W hW phase) :=
  ⟨a.β, a.n, a.table, a.size, a.pos, a.flat, a.origin, a.ordinary, a.centre,
   a.arc, a.middle, a.closed, a.hole, a.at_cusp⟩

theorem TablePoint.rows_reread :
    (a.reread (F := F) ℓ' σ' hd W hW phase).rows = a.rows := rfl

end RootedSweep

namespace ArchSlice

variable {B : Type}
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n N bound : ℕ}
    (F : ∀ b, FrameCover (ι b) N bound) (p : Plan R n)
    (ℓ : PrescribedBranch ℂ) (σ : qbar →+* ℂ)

namespace TicketTable
variable {F p ℓ σ} (r : TicketTable F p ℓ σ)

variable (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = ℓ.d)
    (W : ∀ b g h, (r.wire b g h).A → ℝ)
    (hW : ∀ b g h t, W b g h ((r.wire b g h).axis t) = ℓ'.S t)
    (phase : ∀ b g h, (r.wire b g h).A → Circle)

/-- One observation per occupied bin. Each slot keeps the issued step
of the original formal marking, even when the embedding changes. -/
def reread : TicketTable F p ℓ' σ' where
  wire b g h := (r.wire b g h).reread ℓ' σ' hd (W b g h) (hW b g h) (phase b g h)
  point b g h := (r.point b g h).reread (F := F b) ℓ' σ' hd (W b g h) (hW b g h) (phase b g h)
  ticket b g h := ⟨(r.ticket b g h).central, (r.ticket b g h).step, (r.ticket b g h).carries⟩

theorem matrix_reread : (r.reread ℓ' σ' hd W hW phase).matrix = r.matrix := rfl

theorem representative_reread :
    (r.reread ℓ' σ' hd W hW phase).representative = r.representative := rfl

end TicketTable
end ArchSlice
end SectionConjecture.LogBound.SeedEstimates
