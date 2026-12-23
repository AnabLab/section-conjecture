import SectionConjecture.LogBound.RankTests.Test

/-!
# A separate retraction respecting the column weights

Lemma 17.1 (`lem:table`) and [S], the simultaneous
frame criterion. The marker retraction is over the reals and
uses integrality. The active and dormant splittings use their
own complex minors.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice Matrix
open Availability Active

variable [M : World] [Arith M]
  {D E : Type} [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E]
  {k : ★ ℝ} {v : E → ℝ} {w : D → ℝ} {f : Matrix E D (★ ℤ)}

/-- For every cutoff the visible ambient coordinates detect
all the input coordinates of at least that weight. -/
def Reflects (w : D → ℝ) (v : E → ℝ) (a : Matrix E D (★ ℝ)) : Prop :=
  ∀ (t : ℝ) (x : D → ★ ℝ), (∀ j, t ≤ v j → (a *ᵥ x) j = 0) →
    ∀ i, t ≤ w i → x i = 0

/-- Lemma 17.1 (`lem:table`), ordinary upper rows, marker part of
the frame criterion. Restrict to weights ≥ w i on both sides for
each row i of the desired inverse. This submatrix has full column
rank by reflection. Its Gram matrix is integral and nonsingular,
so `Availability.unit_integer` and `MaxEntry.inv` control its
inverse. Extend the resulting row by zero and use lowering on
the omitted columns. No bound on the gaps between weights is used. -/
theorem marker_retraction (hk : Huge k)
    (hc : MaxEntry (Subpower k) (f.map zReal)) (hl : Lowers w v (f.map zReal))
    (hr : Reflects w v (f.map zReal)) :
    ∃ r : Matrix D E (★ ℝ), r * f.map zReal = 1 ∧
      MaxEntry (Subpower k) r ∧ Lowers v w r := by
  sorry

end
end SectionConjecture.LogBound.JointPlan
