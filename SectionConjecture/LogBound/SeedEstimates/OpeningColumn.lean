import SectionConjecture.LogBound.SeedEstimates.IssuedSeats
import SectionConjecture.LogBound.SeedEstimates.SeatTurn

/-!
# Apply the opening at the nominated grade

Trmark 298–318 and 372–378. The issued column uses F. The arithmetic
opening U fixes the measured change U * F⁻¹ on this same grade. This
is used only to read the column at the actual turn, never to choose it.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.LeafSeat

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Wire Wire.Register ValuedLattice GeometricTree
open DigitWindows (copP)
open scoped Alphabet Grid

universe w

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {Param : Type w} [Core.Fits.{w}]
    {band : Param → Region} {i : FI} (s : LeafSeat I R band i)
    (U F : Param → ∀ b (K : Region), R b K.len → GL (I b).α ℤ_[2])

/-- Reset the measured seats by the change between the two prescribed openings. -/
def changeAt (π : Param) (b : B) (K : Region) (j : R b K.len) : GL (I b).α ℤ_[2] :=
  U π b K j * (F π b K j)⁻¹

/-- The leaf of the fixed graph depends only on the issued reset. -/
def issuedAt (π : Param) :
    M5.FiniteDiagram (pageWire i (band π)) (Band.regionWire (band π) i) :=
  (M5.FiniteDiagram.single (Band.regionWire (band π) i)).col
    (C := Band.regionWire (band π) i) (copP (band π) (s.seatShift (F π) π).val)

set_option maxHeartbeats 400000 in
/-- Convert the reading supplied by the occupied seat to the graph
and action written in the scheduled order of this page. -/
theorem opening_column {P : Type} (Y : P → PointComparison i) :
    ∀ᵂ M, ∀ [BandRules M] {a : ★ Arena} {t : Temp}
      {k β : ★ℝ} {v : ℕ} {N : ℕ → ℕ} {b : RegisterModel (sLog k) a t}
      {d : Measure k β v N b.toValuedLattice}
      {J L : Type} [Fintype J] [DecidableEq J] [FrameIx J]
      {A : Wire} {x : L → A.Register a} {T : L → Case J} {G : L → GL J (★ℚ_[2])}
      (π : ★Param) (l q : ★P) (e : i.α ≃ J) (z : ★(ℤ → GL i.α ℤ_[2])),
      ☆(Motion.liftTurn (s.seatShift (U π) π) = (Y q).move 0) →
      ☆(Motion.Shows Y 1 l q z) →
      (∀ (D : ★(Matrix i i ℤ_[2])) (p : ★(GL i.α ℤ_[2])),
        ☆((s.seatShift ⬡(☆(changeAt U F π)) π).val * D = p.val) →
        PlanStep d (cut band π) e 1 p (X := ☆(pageWire i (band π)))
          ☆((AddMonoidHom.id (Band.regionWire (band π) i).W).prodMap
            (copP (band π) (s.seatShift ⬡(☆(changeAt U F π)) π).val))
          ☆(((M5.FiniteDiagram.single (Band.regionWire (band π) i)).col
            (C := Band.regionWire (band π) i) (copP (band π) D)).holds) x T G) →
      PlanStep d (cut band π) e 1 ☆(z 0) (X := ☆(pageWire i (band π)))
        ☆(M5.FrameReset.wireChange (changeAt U F π) (s.page π))
        ☆((s.issuedAt F π).holds) x T G := by
  eventually M =>
  intro _ a t k β v N b d J L _ _ _ A x T G π l q e z op showz col
  have left := col ☆((s.seatShift (F π) π).val) ☆(z 0) (by
    transfer +merge [op, showz]
    exact s.at_zero π (U π) (F π) op showz)
  refine ‡(PlanStep.compiled i) left rfl ?_ ?_
  · unfold SameHom
    transfer +merge
    rw [s.wireChange_page]
    rfl
  · transfer +merge
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.LeafSeat
