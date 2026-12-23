import SectionConjecture.LogBound.RankTests.Coordinates

/-!
# The two subgroup matrices in a good world

Lemma 17.1. Both squares commute on the original coordinate sets.
Only the ambient square uses the ordered sum of the two lists of
columns.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows ScalarCopy Register Ranks

open Labels
open Shear (twice)
variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J D : FI} {p : Labels f I J}

namespace Chart

variable {X : Restrictions A} {Y : Restrictions B}

/-- The internal matrix of an ambient test. -/
@[implicit_reducible] def primary [M : World] (e : Chart p.left D X) (i : ★ ℕ) :
    Band.IMat ((columns I).sum (columns J)) (columns D) ℤ := ☆(e.F i)

/-- The internal matrix of a test just on the scalar columns. -/
@[implicit_reducible] def scalar [M : World] (e : Chart p.right D Y) (i : ★ ℕ) :
    Band.IMat (columns J) (columns D) ℤ := ☆(e.F i)

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]

omit [∀ j, Alphabet (B j)] in
/-- The full square after reading both copies. -/
theorem first (e : Chart p.left D X) : ∀ᵂ M, ∀ [ExactWireKit M] (i : ★ ℕ),
    (p.first i).comp ((Register.inc (paired X) i).comp (e.param i)) =
      (p.band i).mapZ (e.primary i) := by
  eventually M =>
  intro _ i
  ext x
  unfold Labels.first wire Register.inc sub paired param Band.mapZ Band.wire columns band
    Ix.sum primary at *
  transfer +merge
  exact DFunLike.congr_fun (square (p.left i) (e.g i) (e.F i) (e.coordinates i)) x

omit [∀ j, Alphabet (A j)] in
/-- The scalar square uses the identical parametrization convention. -/
theorem second (e : Chart p.right D Y) : ∀ᵂ M, ∀ [ExactWireKit M] (i : ★ ℕ),
    (p.second i).comp ((Register.inc (paired Y) i).comp (e.param i)) =
      (p.band i).mapZ (e.scalar i) := by
  eventually M =>
  intro _ i
  ext x
  unfold Labels.second wire Register.inc sub paired param Band.mapZ Band.wire columns band scalar at *
  transfer +merge
  exact DFunLike.congr_fun (square (p.right i) (e.g i) (e.F i) (e.coordinates i)) x

end Chart

end
end SectionConjecture.LogBound.RankTests
