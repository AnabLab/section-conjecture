import SectionConjecture.LogBound.SeedEstimates.TurnFrames
import SectionConjecture.LogBound.SeedEstimates.PageMirror

/-!
# The input change on a repeated grade

Trmark 298–318 and 372–378. The return and the issued reset are
specified per grade. Their quotient acts there for every occurrence,
even when the plan takes a different route to the same leaf.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.LeafSeat

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport GeometricTree

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {P : Type*}
    {band : P → Region} {i : FI} (s : LeafSeat I R band i)

/-- The shift of the chosen grade takes its own issued reset to the
zero turn retained by the plan. The diagonal need not be the opening. -/
theorem at_zero (π : P) (U F : ∀ b (K : Region), R b K.len → GL (I b).α ℤ_[2])
    {Q : Type} {Y : Q → PointComparison i} {l q : Q} {x : ℤ → GL i.α ℤ_[2]}
    (opening : Motion.liftTurn (s.seatShift U π) = (Y q).move 0)
    (showing : Motion.Shows Y 1 l q x) :
    (s.seatShift (fun b K j => U b K j * (F b K j)⁻¹) π).val *
      (s.seatShift F π).val = (x 0).val := by
  have eq : Motion.liftTurn (s.seatShift U π) = Motion.liftTurn (x 0) := by
    rw [opening, (showing 0).1]
    simp [Motion.read, Motion.frame]
  have val : (s.seatShift U π).val = (x 0).val := by
    apply Matrix.map_injective (IsFractionRing.injective ℤ_[2] ℚ_[2])
    exact congrArg Units.val eq
  rw [← val]
  obtain ⟨b, rfl, grade⟩ := s
  change ((U b (band π) (grade π) * (F b (band π) (grade π))⁻¹) *
    F b (band π) (grade π)).val = _
  rw [inv_mul_cancel_right]
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.LeafSeat
