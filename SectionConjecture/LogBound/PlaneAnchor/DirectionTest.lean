import SectionConjecture.LogBound.PlaneAnchor.ShearEquation
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# One polynomial test for the projection direction

Take both resultants at their prescribed degrees. This keeps the test
polynomial in the slope before the coefficients specialize. On the
chosen chart we divide the equation by its leading coefficient, so we
also record the effect of this rescaling on each resultant.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial
open scoped Polynomial.Bivariate

variable {R S : Type} [CommRing R] [CommRing S]

/-- The derivative resultant at a fixed degree, even at bad specializations. -/
def ramification (d : ℕ) (P : R[X]) : R :=
  P.resultant P.derivative d (d - 1)

theorem ramification_map (d : ℕ) (P : R[X]) (f : R →+* S) :
    ramification d (P.map f) = f (ramification d P) := by
  rw [ramification, derivative_map, resultant_map_map]
  rfl

theorem ramification_scale (d : ℕ) (P : R[X]) (c : R) :
    ramification d (C c * P) = c ^ (d - 1 + d) * ramification d P := by
  rw [ramification, derivative_C_mul, resultant_C_mul_left, resultant_C_mul_right,
    pow_add, mul_assoc]
  rfl

/-- The three nonvanishing conditions used for the two vertical covers. -/
def directionValue (d m : ℕ) (l : R) (P : R[X][Y]) : R :=
  let D := ramification d P
  l * (D.coeff m * ramification m D)

theorem directionValue_map (d m : ℕ) (l : R) (P : R[X][Y]) (f : R →+* S) :
    directionValue d m (f l) (P.map (mapRingHom f)) = f (directionValue d m l P) := by
  simp only [directionValue, ramification_map, coe_mapRingHom, coeff_map, map_mul]

theorem map_shear (s : R) (F : MvPolynomial (Fin 2) R) (f : R →+* S) :
    (shear s F).map (mapRingHom f) = shear (f s) (MvPolynomial.map f F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [shear]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp]
    fin_cases i <;> simp [shear, CC]

/-- A single denominator on the ring of the marked chart.
Here L is the value of the projective equation at the centre of projection. -/
def directionTest (d m : ℕ) (L : R[X]) (F : MvPolynomial (Fin 2) R) : R[X] :=
  directionValue d m L (shear X (MvPolynomial.map C F))

theorem directionTest_eval (d m : ℕ) (L : R[X]) (F : MvPolynomial (Fin 2) R)
    (f : R →+* S) (s : S) :
    ((directionTest d m L F).map f).eval s =
      directionValue d m ((L.map f).eval s) (shear s (MvPolynomial.map f F)) := by
  let t := (evalRingHom s).comp (mapRingHom f)
  have comp : t.comp C = f := by ext; simp [t]
  change t (directionValue d m L (shear X (MvPolynomial.map C F))) =
    directionValue d m (t L) _
  rw [← directionValue_map, map_shear, MvPolynomial.map_map, comp]
  simp [t]

end SectionConjecture.LogBound.PlaneAnchor.Comb
