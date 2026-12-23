import SectionConjecture.LogBound.Construction.Retraction

/-!
# Rectangular quotient tests before choosing frames

Lemma 17.1 (`lem:table`), the ordinary determinant bound
of §17.3, and [S], lines 11313–11344. Compress a rectangular
test before applying the simultaneous retraction argument.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence PeriodBounds FlagInterpolation Matrix
open Construction

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
  {K : Type} [Field K] [Readout V K]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : V → Prop} {F : Tape K I} {G : Tape K J} {f : Matrix J I K}

/-- A rectangular quotient test at one level. The equations
are allowed to be redundant, as are the columns on which we
look for a nonvanishing minor. Only that minor is priced. -/
structure QuotientTest (p : V → Prop) (F : Tape K I) (G : Tape K J)
    (f : Matrix J I K) (t : ℤ) where
  m : ℕ
  l : ℕ
  C : Matrix I (Fin m) K
  Q : Matrix (Fin l) J K
  columns : MaxEntry p C
  rows : MaxEntry p Q
  kills : ∀ y ∈ G t, Q *ᵥ y = 0
  detects : ∀ x, Q *ᵥ (f *ᵥ x) = 0 → x ∈ F t
  n : ℕ
  rank : Module.finrank K (LinearMap.range (Matrix.mulVecLin (Q * f))) ≤ n
  row : Fin n ↪ Fin l
  col : Fin n ↪ Fin m
  nonzero : ((Q * f * C).submatrix row col).det ≠ 0
  inverse : Holds p ((Q * f * C).submatrix row col).det⁻¹

/-- Lemma 17.1 (`lem:table`), common upper entries and §17.3.
Select the rows and columns of the priced maximal minor. To
recover detection on all columns, show that projecting to the
selected rows is injective on the image of Q f, using the
dimension bound and the n independent projected columns.
Include the zero quotient. -/
theorem QuotientTest.minor {t : ℤ} (z : QuotientTest p F G f t) :
    Nonempty (Minor p F G f t) := by
  sorry

/-- The ordinary test for each of the two filtrations.
The choice of a minor can vary with the level. -/
structure Ordinary (p : V → Prop) (F : Tape K I) (G : Tape K J)
    (f : Matrix J I K) : Prop where
  closed : Alcove p
  small : MaxEntry p f
  maps : Maps F G f
  anti : Antitone G
  tests : ∀ t, Nonempty (QuotientTest p F G f t)

/-- No simultaneous pivot for distinct levels is required. -/
theorem Ordinary.graded (h : Ordinary p F G f) : Graded p F G f :=
  ⟨h.closed, h.small, h.maps, h.anti, fun t => (h.tests t).some.minor⟩

end
end SectionConjecture.LogBound.JointPlan
