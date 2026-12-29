import SectionConjecture.LogBound.SeedEstimates.TicketWords

/-!
# Both ends of the column at a ticket

Trmark 194–211, 298–318 and 372–378. At the initial open point the
comparison to the original sheet is made after removing the prefix.
Restore the prefix on the right. Changing the source of the column
also changes the source of the return, so the recentering is unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups
open HodgeState Transport.PeriodCalibration Matrix
open MarkedCharts MovingGates Wire.Letters RootedSweep
open scoped Grid Alphabet

variable {B : Type} [Fintype B] {I : B → Type} [∀ j, DecidableEq (I j)] [∀ j, Fintype (I j)]
    {R : B → ℕ → Type} {m N det : ℕ} {F : ∀ j, FrameCover (I j) N det}
    {p : Plan R m} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (s : TicketTable F p ℓ σ)

omit [Fintype B] in
/-- Use the two frame changes on the actual leaf arrow. The change at
the seed is fixed by the two tickets on the same wire. The change at
the domain acts on both openings used in the recenter equation. -/
theorem normalized_column (b : B) (g : Bin R b) (h : Occupied p b g)
    (raw : Wire.Ticket (LetterTable.write (s.wire b g h) (s.point b g h).rows))
    (A V G H : GL (I b) ℤ_[2])
    (E code : GL (I b) (Word g.r))
    (change : ∀ Z Q, reduceP g.r (Q * (G * Z)⁻¹) * s.matrix b g h =
      reduceP g.r (Q * Z⁻¹) *
        raw.matrix (LetterTable.program (s.wire b g h) (s.point b g h).rows))
    (opened : reduceP g.r (V * A⁻¹) = E)
    (same : s.matrix b g h *
        (raw.matrix (LetterTable.program (s.wire b g h) (s.point b g h).rows))⁻¹ *
        (E * reduceP g.r A) * (reduceP g.r H)⁻¹ = code) :
    reduceP g.r (G * V * H⁻¹) = code ∧
      ∀ P : GL (I b) ℤ_[2], (P * H⁻¹) * (G * V * H⁻¹)⁻¹ = P * (G * V)⁻¹ := by
  have restored : E * reduceP g.r A = reduceP g.r V := by
    rw [← opened, ← map_mul, inv_mul_cancel_right]
  constructor
  · rw [map_mul, map_inv, (opening_word change V).2, ← restored]
    exact same
  · intro P
    rw [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable
