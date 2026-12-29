import SectionConjecture.LogBound.SeedEstimates.TicketGraph
import SectionConjecture.LogBound.SeedEstimates.OpeningColumn

/-!
# The issued column at a measured grade

Trmark 194–211 and 299–318. The opening at the end of the prefix
is read on the original closed sheet. Its hot end uses the same
change as the incident plan arrows. The seed end uses the change
of the issued ticket on this grade.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows OrdinaryTree LeafSeat Transport GeometricTree
open scoped LaurentSeries Grid Alphabet

variable {L : Region} {i : FI}

/-- Read the arrow of the opening on its own two frames, and on
the joint ticket. The reference is in the issued coordinates. -/
structure OpeningReading (L : Region) (i : FI) where
  arm : GL i.α ℤ_[2]
  opened : GL i.α (Word L)
  ticket : OpeningFrames L i
  toSeed : GL i.α (Word L)
  toHot : GL i.α (Word L)

namespace OpeningReading

variable (x : OpeningReading L i) (v : OpeningFrames L i)
    (code : GL i.α (Word L)) (B G : GL i.α ℤ_[2])

/-- Both comparisons refer to the same ticket matrix. The change
from the raw ticket to the integral bases precedes normalization. -/
structure AtGrade : Prop where
  initial : reduceP L (B * x.arm⁻¹) = x.opened
  restored : v.arrow = x.opened * reduceP L x.arm
  seed : v.seed = reduceP L G
  raw : x.toSeed * x.ticket.arrow = v.arrow * x.toHot
  effectiveSeed : v.seed = x.ticket.seed * x.toSeed⁻¹
  effectiveHot : v.hot = x.ticket.hot * x.toHot⁻¹
  normalized : x.ticket.seed * x.ticket.arrow * x.ticket.hot⁻¹ = code

/-- Restore the prefix before using the two changes of coordinates.
The full opening on this grade is G B. The quotient in the hot frame
is the same word as on the reference page. -/
theorem AtGrade.column (h : x.AtGrade v code B G) :
    v.seed * v.arrow = reduceP L (G * B) ∧ v.seed * v.arrow * v.hot⁻¹ = code := by
  constructor
  · rw [h.restored, ← h.initial, ← map_mul, inv_mul_cancel_right, h.seed, map_mul]
  · have left : v.seed * v.arrow * x.toHot = x.ticket.seed * x.ticket.arrow := by
      rw [mul_assoc, ← h.raw, h.effectiveSeed, ← mul_assoc, inv_mul_cancel_right]
    rw [h.effectiveHot, _root_.mul_inv_rev, inv_inv, ← mul_assoc, left, h.normalized]

end OpeningReading

variable {J : Type} {I : J → FI} {R : J → ℕ → Type} {Param : Type*} {band : Param → Region}

/-- Take the product on the physical grade, even if several occurrences
use the same seat. -/
theorem OrdinaryTree.LeafSeat.seatShift_mul (s : LeafSeat I R band i) (π : Param)
    (G B : ∀ b (K : Region), R b K.len → GL (I b).α ℤ_[2]) :
    s.seatShift (fun b K j => G b K j * B b K j) π = s.seatShift G π * s.seatShift B π := by
  obtain ⟨b, rfl, grade⟩ := s
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
