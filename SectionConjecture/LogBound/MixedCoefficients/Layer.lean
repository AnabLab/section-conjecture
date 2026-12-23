import SectionConjecture.LogBound.MixedCoefficients.Data

/-!
# Recover the coefficient in one weighted layer

Theorem C.2 (`thm:many`). Several monomials can have the same
degree on a line. The tuple of all directions still separates them.
-/

namespace SectionConjecture.LogBound.MixedCoefficients

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places PadicSchanuel
open scoped Classical

variable {m : ℕ}

/-- Theorem C.2 (`thm:many`), finite Laurent sum in the direction
variables. The given index belongs to the layer because every
weight is positive. The exponent map is injective, so there is
just one summand at this exponent, even for nonzero pole orders. -/
theorem slice_coeff {w : Fin m → ℕ} (hw : ∀ i, 0 < w i)
    (p : Fin m → ℕ) (c : (Fin m → ℕ) → ℂ) (a : Fin m → ℕ) :
    (slice w p c (degree w a)).coeff (exponent p a) = c a := by
  sorry

end
end SectionConjecture.LogBound.MixedCoefficients
