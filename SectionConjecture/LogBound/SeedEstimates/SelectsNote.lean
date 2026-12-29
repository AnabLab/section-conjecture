import SectionConjecture.LogBound.SeedEstimates.LabelledLeaf

/-!
# The selected grade of a marked sheet

Use the prescribed identification of columns at the selected block. The
smooth note retains its binary marking throughout the change of coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped LaurentSeries Alphabet

universe w

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {P : Type w} [Core.Fits.{w}]
  {band : P → Region} {n : FI}

omit [Core.Fits] in
/-- Selecting the issued grade gives its recentered state in the seat's frame. -/
private theorem LeafSeat.selected_eq (s : LeafSeat I R band n) {a : Arena}
    (π : P) (W : LocalScale a) (f : HodgeState.Flags (cols I) R) (T : ℝ) :
    s.selected π T (HodgeState.states (fun i => W (i, -i)) f) =
      HodgeState.recenter (s.note π f) (fun i => W (i, -i)) (band π) := by
  obtain ⟨b, rfl, g⟩ := s
  exact emitted (I := cols I) (R := R) W (band π) b (g π) T f

/-- The antidiagonal reading on the actual band is the installed seed register. -/
theorem LeafSeat.selectsNote (s : LeafSeat I R band n) : s.SelectsNote := by
  unfold SelectsNote
  eventually M =>
  intro a π W f T
  unfold seedSource song readout smooth cut
  transfer +merge
  exact s.selected_eq π W f T

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
