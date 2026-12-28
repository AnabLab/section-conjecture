import SectionConjecture.LogBound.SeedEstimates.LedgerTickets
import SectionConjecture.LogBound.SeedEstimates.IssuedRoom

/-!
# Issue the tickets from the marks at the zero vertices

Trmark 197–220, 257–266 and 298–318. The marked row uses the deck
element of the named vertex. Its inverse carries the row back to
the given sheet. All visits to this vertex retain the same element.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts MarkedSystems
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Matrix RootedSweep TraceCharts EndpointBase
open scoped Grid Alphabet

namespace Wire.AtRoom

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire L ℓ σ} (r : w.AtRoom 0)

/-- Use the inverse of the actual translation of the first visit.
The same operation works after writing the shear letters. -/
def ticket (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X) :
    Wire.Ticket w where
  central := ⟨vertexMarking (M := w.M.atVertex r.c r.clear r.order r.pitch)
      (U := w.U.withVertex r.c) r.lift, by
    erw [r.original]
    have h : IsVertex w.M w.U w.S.c Polynomial.X (w.γ 0).1 :=
      (congrArg₂ (fun c a => IsVertex w.M w.U c a (w.γ 0).1) centre arc).mp (w.γ 0).2
    rw [← isVertex_iff_isMixed]
    exact h.push r.g⁻¹⟩
  step := r.g⁻¹
  carries := r.original.symm

/-- Changing the letter table keeps the chosen sheet and deck element. -/
def write (a : LetterTable L w.M.G w.r.n) : (LetterTable.write w a).AtRoom 0 :=
  ⟨r.c, r.clear, r.order, r.pitch, r.lift, r.g, r.marked⟩

end Wire.AtRoom

namespace TicketTable

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n N bound : ℕ}
    {F : ∀ b, FrameCover (ι b) N bound} {p : Plan R n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (wire : ∀ b (g : Bin R b), Occupied p b g → Wire ⟨Groups.FI.of (ι b), g.r⟩ ℓ σ)
    (point : ∀ b g h, TablePoint (F b).G (wire b g h))
    (room : ∀ b g h, (wire b g h).AtRoom 0)

/-- The actual occupied bins of a page, registered before any rereading. -/
def ofRooms : TicketTable F p ℓ σ where
  wire := wire
  point := point
  ticket b g h := ((room b g h).write (point b g h).rows).ticket
    (point b g h).centre (point b g h).arc

theorem ofRooms_step (b) (g : Bin R b) (h : Occupied p b g) :
    (ofRooms wire point room).fullStep b g h =
      (point b g h).table.deck.symm ((room b g h).g)⁻¹ := rfl

theorem ofRooms_over {S : Type} {hall : S → Hall} (frames : ∀ s, SeedFrames (hall s))
    (levels : S → ℕ) (line : B → S)
    (same : ∀ b, (⟨(F b).C.W, (F b).toSeedFrames⟩ : Σ H, SeedFrames H) =
      ⟨hall (line b), frames (line b)⟩)
    (atLevel : ∀ b g h, (point b g h).n = levels (line b)) :
    (ofRooms wire point room).Over frames levels line :=
  fun b => ⟨same b, atLevel b⟩

end TicketTable
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
