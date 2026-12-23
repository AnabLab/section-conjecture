import SectionConjecture.LogBound.LocalTaylor.Data

/-!
# An inverse for truncated multiplication

Lemma 21.5 (`lem:fixD`) uses the inverse frame on the incoming
side of the change of coordinates. Only products through the last
retained coefficient matter.
-/

open Matrix

namespace SectionConjecture.LogBound.LocalTaylor

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- Lemma 21.5 (`lem:fixD`) and [S], lines 9238–9257.
The (i,j) block of the matrix product vanishes for i < j.
Otherwise the sum over intermediate modes from j to i is the
degree i−j coefficient of the product, in the given matrix order. -/
theorem jet_inverse {F G : ℕ → Matrix X X ℂ} (h : InverseTo n F G) :
    jet n F * jet n G = 1 := by
  sorry

end
end SectionConjecture.LogBound.LocalTaylor
