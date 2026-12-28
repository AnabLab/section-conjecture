import SectionConjecture.LogBound.SeedEstimates.LedgerTickets
import SectionConjecture.LogBound.SeedEstimates.IssuedRoute

/-!
# The fixed H pattern on an issued ticket table

Trmark 189–220 (#3672 8151502652, point 1). At each occupied bin the
normalized start is the central frame, and every auxiliary tip reads the
issued shear on the very walks and markings of `OnReserved`. The fixed program
and the central incidences are matched elsewhere: at `HPick` and at the
choice of the pattern.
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

namespace Wire

/-- The walks and markings chosen at every pair of angles, as in the witness
of `Wire.Letters.OnReserved`. -/
structure ReservedPick {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : Wire b ℓ σ) where
  J : Type
  T : J → Type
  [top : ∀ j, TopologicalSpace (T j)]
  P : ∀ j, MarkedLines (T j)
  B : ∀ j, MarkedBlock (P j) b.n
  Z : J → Type
  c : ∀ j, ShearRoutes (B j).gen (Z j)
  wet : w.Wet
  τ : Circle → Circle → Equiv.Perm b.X
  j : Circle → Circle → J
  y : ∀ x θ, (P (j x θ)).Y
  o : ∀ x θ, ExcursionOrder (fun i => ((c (j x θ)).line i).n) w.r.n
  s : ∀ x θ, HyperbolicMarking (P (j x θ)) ((P (j x θ)).base (y x θ))
  m : ∀ x θ, MarkedLine w.M (s x θ).p b

attribute [instance] ReservedPick.top

end Wire

namespace TicketTable

variable [Tangent.Current] {B : Type} [Fintype B]
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n N bound : ℕ}
    {F : ∀ b, FrameCover (ι b) N bound} {p : Plan R n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (t : TicketTable F p ℓ σ)

/-- **The fixed H pattern at an issued table.** The start uses the central
frame of the ticket: the normalized tangential frame pushed by the translation
of the shot at the zero vertex (`CuspPattern.translate`). The tips are read on
the walks `d` that also witness `OnReserved`. -/
structure FixedPattern
    (d : ∀ b g h, Wire.ReservedPick (LetterTable.write (t.wire b g h) (t.point b g h).rows)) :
    Prop where
  /-- The normalized start is the central frame, so the step is trivial. -/
  start : ∀ b g h, (t.ticket b g h).step = 1
  /-- Every auxiliary tip reads the issued shear in the translated frame. -/
  tips : ∀ b g h (x θ : Circle),
    (LetterTable.letters (t.wire b g h) (t.point b g h).rows).AtTips (d b g h).wet
      ((d b g h).s x θ) ((d b g h).m x θ) ((d b g h).τ x θ) ((d b g h).o x θ) x

variable {t}

/-- The feed of each bin is then the identity. -/
theorem FixedPattern.matrix_eq_one
    {d : ∀ b g h, Wire.ReservedPick (LetterTable.write (t.wire b g h) (t.point b g h).rows)}
    (hp : t.FixedPattern d) (b : B) (g : Bin R b) (h : Occupied p b g) :
    t.matrix b g h = 1 := by
  rw [TicketTable.matrix, Wire.Ticket.matrix, hp.start b g h, map_one]

end TicketTable
end ArchSlice
end SectionConjecture.LogBound.SeedEstimates
