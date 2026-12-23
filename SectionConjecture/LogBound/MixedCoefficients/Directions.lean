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
  obtain ⟨d, hd⟩ := Laurent.exists_box_family (fun _ : Unit ↦ f)
  have hbox := hd ()
  by_cases hj : j ∈ Laurent.box (Fin m) d
  · obtain ⟨g⟩ := Laurent.exists_interpolationGrid (.fin v) (Fin m) d
    have hcoeff : f.coeff j = ∑ t : g.J, g.w j t * Laurent.eval (.id ℂ) (g.u t) f := by
      simpa [Laurent.powz] using g.extract hj (.id ℂ) 1 hbox
    rw [hcoeff]
    refine (v.nonarch.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ ?_)
    intro t _
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (g.w_le_one j t)).trans (h (g.u t) (g.unit t))
  · have hj0 : f.coeff j = 0 := Finsupp.notMem_support_iff.mp fun hj' ↦ hj (hbox hj')
    rw [hj0, map_zero]
    exact hC

end
end SectionConjecture.LogBound.MixedCoefficients
