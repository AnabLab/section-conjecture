import OAI.AlgebraicGeometry.ZilberPink.Availability.DeterminantCost
import OAI.AlgebraicGeometry.ZilberPink.Availability.FilteredSplitting

/-!
# Simultaneous retractions from quotient minors

Lemma 17.1 (`lem:table`), the check of the common upper entries,
and [S], lines 11313–11344. Each level uses its own rows and
columns. In particular these tests require no simultaneous inverse
for the family of ordinary jet matrices.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence PeriodBounds FlagInterpolation Matrix

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
  {K : Type} [Field K] [Readout V K]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : V → Prop} {F : Tape K I} {G : Tape K J} {f : Matrix J I K}

/-- The rows annihilate the ambient step and detect the restriction
modulo the source step. The columns only need to invert that quotient.
A zero-dimensional quotient is allowed. -/
structure Minor (p : V → Prop) (F : Tape K I) (G : Tape K J) (f : Matrix J I K)
    (t : ℤ) where
  n : ℕ
  A : Matrix I (Fin n) K
  B : Matrix (Fin n) J K
  columns : MaxEntry p A
  rows : MaxEntry p B
  kills : ∀ y ∈ G t, B *ᵥ y = 0
  detects : ∀ x, B *ᵥ (f *ᵥ x) = 0 → x ∈ F t
  nonzero : (B * f * A).det ≠ 0
  inverse : Holds p (B * f * A).det⁻¹

/-- One list of quotient tests for one of the two flags. The
polynomial cost class is closed under finite sums and products. -/
structure Graded (p : V → Prop) (F : Tape K I) (G : Tape K J) (f : Matrix J I K) : Prop where
  closed : Alcove p
  small : MaxEntry p f
  maps : Maps F G f
  anti : Antitone G
  tests : ∀ t, Nonempty (Minor p F G f t)

/-- Lemma 17.1 (`lem:table`), [S] lines 11313–11344. Construct
a single filtered left inverse from the individual quotient inverses.
One route is to let qᵢ be A(B f A)⁻¹B at degree i. The maps
(1 − qᵢ f) qᵢ₊₁ land in Fᵢ and vanish on Gᵢ₊₁. After precomposing
with f their sum telescopes from −N to N. For the cost use
`MaxEntry.inv` in the pinned OAI dependency. -/
theorem Graded.split {N : ℕ} (h : Graded p F G f) (fit : Fits N F) :
    SplitMono p F G f := by
  sorry


end
end SectionConjecture.LogBound.Construction
