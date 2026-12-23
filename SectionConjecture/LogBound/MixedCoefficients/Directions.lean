import SectionConjecture.LogBound.MixedCoefficients.Data

/-!
# The unit torus at a finite place

Theorem C.2 (`thm:many`). The interpolation grid in the [S]
formalization gives an alternative proof of the Laurent polynomial
step, valid for the absolute value transported to the coefficient
field ℂ.
-/

namespace SectionConjecture.LogBound.MixedCoefficients

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places PadicSchanuel
open scoped Classical

variable {m : ℕ}

/-- Theorem C.2 (`thm:many`), recovery on the unit torus.
Use `Laurent.exists_box_family` and
`Laurent.exists_interpolationGrid (.fin v)`. For a coefficient in
the box, specialize `InterpolationGrid.extract` to the identity
embedding and the unit vector. Each weight has absolute value at
most one and `v.nonarch` bounds the sum. Outside the box use zero. -/
theorem coefficient_bound (v : FinitePlace) (f : Laurent (Fin m))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : Fin m → ℂˣ, (∀ i, v.abv (u i) = 1) →
      v.abv (Laurent.eval (.id ℂ) u f) ≤ C) (j : Fin m → ℤ) :
    v.abv (f.coeff j) ≤ C := by
  sorry

end
end SectionConjecture.LogBound.MixedCoefficients
