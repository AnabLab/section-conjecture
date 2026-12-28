import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The projection onto x + s y

The outer polynomial variable is the unchanged ordinate. The derivative
along a sheet at fixed abscissa is the shear of the corresponding linear
combination of the two partials.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial
open MvPolynomial (pderiv)
open scoped Polynomial.Bivariate

variable {R : Type} [CommRing R]

/-- The equation in coordinates a = x + s y and y. -/
def shear (s : R) : MvPolynomial (Fin 2) R →+* R[X][Y] :=
  MvPolynomial.eval₂Hom (C.comp C) ![C X - CC s * Y, Y]

/-- The vertical direction in the original chart. -/
def polar (s : R) (F : MvPolynomial (Fin 2) R) :=
  pderiv 1 F - MvPolynomial.C s * pderiv 0 F

theorem eval_shear (s : R) (F : MvPolynomial (Fin 2) R) (a y : R) :
    ((shear s F).map (evalRingHom a)).eval y = MvPolynomial.eval ![a - s * y, y] F := by
  rw [map_evalRingHom_eval]
  induction F using MvPolynomial.induction_on with
  | C c => simp [shear]
  | add p q hp hq => rw [map_add, evalEval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, evalEval_mul, hp, map_mul, MvPolynomial.eval_X]
    fin_cases i <;> simp [shear, evalEval_C]

theorem derivative_shear (s : R) (F : MvPolynomial (Fin 2) R) :
    (shear s F).derivative = shear s (polar s F) := by
  unfold polar
  induction F using MvPolynomial.induction_on with
  | C c => simp [shear]
  | add p q hp hq =>
    rw [map_add, derivative_add, hp, hq]
    simp only [map_sub, map_mul, map_add]
    ring
  | mul_X p i hp =>
    rw [map_mul, derivative_mul, hp]
    simp only [MvPolynomial.pderiv_mul, map_add, map_sub, map_mul]
    fin_cases i <;>
      simp [shear, CC, MvPolynomial.pderiv_X] <;> ring

theorem horizontal_shear (s : R) (F : MvPolynomial (Fin 2) R) (y : R) :
    ((shear s F).eval (C y)).derivative = (shear s (pderiv 0 F)).eval (C y) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [shear]
  | add p q hp hq =>
    rw [map_add, eval_add, derivative_add, hp, hq, map_add, map_add, eval_add]
  | mul_X p i hp =>
    rw [map_mul, eval_mul, derivative_mul, hp]
    fin_cases i <;>
      simp [shear, CC, MvPolynomial.pderiv_X] <;> ring

end SectionConjecture.LogBound.PlaneAnchor.Comb
