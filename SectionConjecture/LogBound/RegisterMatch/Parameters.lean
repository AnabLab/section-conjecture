import SectionConjecture.LogBound.RegisterMatch.Layout

/-!
# The two scalar lists with the original truncations

Proposition `prop:scajunction`, displayed degrees. An input is
a list of polynomials of degree at most R−1, the order of each
polylogarithm is R, and the output degree is at most 2R−2.
-/

namespace SectionConjecture.LogBound.RegisterMatch

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel PolyAction

/-- Indices of the actual two-sided scalar diagram. -/
structure Parameters where
  moving : FI
  y : FI
  q : FI
  equations : FI
  inputs : FI
  sel : y.α → q.α
  anchor : y.α
  R : ℕ
  large : 1 < R

namespace Parameters
variable (z : Parameters)

/-- The scalar calculation uses degree 2R−1 as a common
reference grade for all wires. -/
abbrev model : Polylogarithm.Shape where
  Q := z.q.α
  Y := z.y.α
  S := z.equations.α ⊕ Bool × (Unit ⊕ z.inputs.α ⊕ z.inputs.α)
  O := Bool
  sel := z.sel
  R := 2 * z.R - 1
  d := z.R - 1
  D := z.R
  D_pos := Nat.zero_lt_of_lt z.large
  poly_le := by have := z.large; omega
  index := fun _ => z.R
  index_pos := fun _ => Nat.zero_lt_of_lt z.large
  index_le := by have := z.large; intro; omega

variable (I : Type) [Fintype I] [DecidableEq I]

/-- The second coefficient list uses one block per index.
The coordinate of degree 2R−1 is absent on both sides. -/
abbrev systems : Systems where
  moving := z.moving
  duplicate := FI.of (I × Mon z.y.α (z.R - 1))
  equations := z.equations
  inputs := z.inputs
  output := FI.of (Mon z.q.α (2 * z.R - 2))

/-- The two lists give a layout, without reindexing or
hypotheses on the sizes of their respective slots. -/
def layout : Layout (z.systems I) z.model I (2 * z.R - 2) where
  dup := Equiv.refl _
  slots := Equiv.refl _
  sides := Equiv.refl _
  coeff := Equiv.refl _
  common := fun _ => rfl
  anchor := z.anchor
  positive := z.large
  degree := by
    change 2 * z.R - 2 < 2 * z.R - 1
    have := z.large
    omega

end Parameters

end
end SectionConjecture.LogBound.RegisterMatch
