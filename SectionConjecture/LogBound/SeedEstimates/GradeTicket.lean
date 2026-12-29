import SectionConjecture.LogBound.SeedEstimates.SeatOpening

/-!
# Comparing a measured ticket with the issued reference

Trmark 194–211 and 299–318. Use the effective change at every
middle vertex. At a leaf the two comparisons use the same joint
matrix. The output comparison includes the last cold arrow.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid DigitWindows OrdinaryTree LeafSeat Transport
open scoped LaurentSeries Grid Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)
    {J : Type} {I₀ : J → FI} {R₀ : J → ℕ → Type}
    {Param : Type} {band : Param → Region} (seats : Allocation a.cold.plan.tree I₀ R₀ band)
    (π : Param) (B₀ G : ∀ b (K : Region), R₀ b K.len → GL (I₀ b).α ℤ_[2])
    (t r : a.TicketDiagram (band π))

local notation "tree₀" => Plan.tree a.cold.plan
local notation "word₀" => fun c => OpeningFrames.arrow (s.plan.openingAt (band π) r.frames c)

/-- The unshifted readings and the changed readings on the same
diagram. The integral readings use the reference joint point, with
the effective change obtained by going back to the measured point
and then applying its prescribed normalization. -/
structure GradeTicket where
  edges : s.plan.readEdges (band π) false t.frames = s.plan.integralWords (band π)
  cold : t.last = dropZ (band π) a.coldEdge.cleared.val
  inside : s.plan.readEdges (band π) true t.frames = s.plan.readEdges (band π) false r.frames
  last : inFrames t.output t.last (s.plan.topChange (band π) t.frames) = r.last
  opening : ∀ c : (tree₀).Code, OpeningReading (band π) ((tree₀).input c).1
  atGrade : ∀ c, (opening c).AtGrade (s.plan.openingAt (band π) t.frames c)
    (word₀ c) ((seats c).seatShift B₀ π) ((seats c).seatShift G π)

/-- Every occurrence of a given seat uses the product on that seat.
The second conclusion identifies the entire relation on the issued page. -/
theorem GradeTicket.compare (h : a.GradeTicket seats π B₀ G t r) :
    (∀ c, let v := s.plan.openingAt (band π) t.frames c
          v.seed * v.arrow =
            reduceP (band π) ((seats c).seatShift (fun b K j => G b K j * B₀ b K j) π)) ∧
    a.ticketGraph (band π) t true = a.ticketGraph (band π) r false := by
  have leaves := fun c => OpeningReading.AtGrade.column _ _ _ _ _ (h.atGrade c)
  constructor
  · intro c
    dsimp only
    rw [LeafSeat.seatShift_mul]
    exact (leaves c).1
  · exact a.ticketGraph_eq (band π) t r h.inside h.last fun c => (leaves c).2

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
