import SectionConjecture.LogBound.GridOrientations.Signs
import SectionConjecture.LogBound.GridProfiles.Resolution

/-!
# Finite resolution of a marked index square
-/

namespace SectionConjecture.LogBound.GridInputs

open OAI.NumberTheory.Transcendence.PeriodBounds

local instance : Digit := ⟨2, Nat.prime_two⟩

/-- §23.8, Theorem 19.1 (`thm:pair5`) and [A, §G.8,
Corollary G.11, lines 13339–13390]. For the already marked
square, propagate the anchor profiles along antidiagonals
by rank-two transport. Retain the lengths of all the steps
on a sufficiently large band, with radius 2 + 12N. -/
theorem resolve : Resolution :=
  GridProfiles.resolve fun Z t _ _ _ => GridOrientations.signs Z t

end SectionConjecture.LogBound.GridInputs
