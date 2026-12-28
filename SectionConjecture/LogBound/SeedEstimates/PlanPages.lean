import SectionConjecture.LogBound.SeedEstimates.RequestTable
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.FrameSeats

/-!
# Reserving the blocks of the live plans

Trmark 7–19 and trcal 238–246. Each occurrence of a live plan has its
own block. In the table fixed before the measurements, the frame at a
code has the same ordered composite index as in the two landing tests.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.LivePlan

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open FlagInterpolation hiding ht Maps
open Requests RootedSweep
open scoped Grid

variable [Tangent.Current] {Z : Type} [Finite Z]
    {K : Z → IntermediateField ℚ ℂ} {P : ∀ z, Desk (K z) → Prop}
    {D : ∀ z, Subtype (P z)} {ok : ∀ z, Inputs (P z)}
    (s : ∀ z, LivePlan (ok z) (D z))
    (N bound : ∀ z, (s z).plan.tree.Code → ℕ)
    (frames : ∀ z c, FrameCover (frameAt (s z).plan c) (N z c) (bound z c))
    [tags : ∀ z c, Finite (frames z c).Tag]
    (compact : ∀ z c j, IsCompact ((frames z c).V j))

/-- Fix the original code order, the frame charts and the source recipes
before the budget. No selection of a region or a grade is involved. -/
def pages : FramePages where
  Z := Z
  Leaf z := (s z).plan.tree.Code
  recipe z := (s z).plan.tree.recipe
  n z c := ((s z).plan.tree.input c).1
  B z := (s z).plan.tree.Code
  index z c := FI.of (frameAt (s z).plan c)
  N := N
  bound := bound
  frames := frames
  compact := compact

/-- The assignment at either landing is already an assignment in the
reserved family, without a transport of the block or slot labels. -/
abbrev seats (z : Z) {R : (s z).plan.tree.Code → ℕ → Type} {band : ℕ → Region}
    (pick : ∀ c i, R c (band i).len) :
    let r := pages s N bound frames compact
    ∀ c, LeafSeat (r.index z) R band (r.n z c) :=
  allocation (s z).plan (band := band) pick

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.LivePlan
