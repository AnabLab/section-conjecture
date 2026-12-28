import SectionConjecture.LogBound.PlaneAnchor.FormMinor

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

theorem eval₂_test {R K : Type} [CommRing R] [CommRing K] (d : ℕ)
    (f : R →+* K) (a : Terms d → K) :
    eval₂ f a (test d R) = (matrix d (form a)).det := by
  let φ := eval₂Hom f a
  -- the universal form specializes to the form with coefficients `a`
  have hF : MvPolynomial.map φ (form (X : Terms d → MvPolynomial (Terms d) R)) = form a := by
    rw [map_form]
    congr 1
    funext m
    exact eval₂Hom_X' f a m
  -- so does every column, through the monomial factor and the partial derivative
  have hcol (j : Terms (bound d)) :
      MvPolynomial.map φ (column d (form (X : Terms d → MvPolynomial (Terms d) R)) j) =
        column d (form a) j := by
    rw [column, column, map_mul, map_monomial, map_one, ← pderiv_map, hF]
  rw [test, ← coe_eval₂Hom, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, matrix, matrix, Matrix.of_apply, Matrix.of_apply,
    ← coeff_map, hcol]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
