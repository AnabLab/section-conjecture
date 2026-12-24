import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagOperators

/-!
# Scale the variables in a marked input

Convert the reversed grades of the pinned polylogarithm back to the indices of §20.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open OAI.NumberTheory.Transcendence MvPolynomial Matrix
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
open PolyAction

variable {A Q : Type} [CommRing A] [Fintype Q] [DecidableEq Q] {d : ℕ}

/-- Scale the arguments of the polynomial, including every coordinate. -/
def stretch (a : A) : Q → MvPolynomial Q A := fun i => C a * X i

/-- On monomial coefficients this scales by the positive degree. -/
theorem stretch_coeffs (a : A) (c : Mon Q d → A) :
    aeval (stretch a) (fromCoeffs c) =
      fromCoeffs (fun u : Mon Q d => a ^ u.val.degree * c u) := by
  have ha : stretch a = PolyAction.affine (diagonal (fun _ : Q => a)) 0 := by
    funext i
    simp [stretch, PolyAction.affine, Matrix.diagonal_apply, apply_ite C, ite_mul]
  rw [ha, aeval_eq_bind₁, bind₁_affine_fromCoeffs, affMat_diagonal]
  refine congrArg fromCoeffs (funext fun i => ?_)
  rw [vecMul_diagonal, evalVec_eq, monoEval_prod, Finsupp.degree_eq_sum,
    Finset.prod_pow_eq_pow_sum, mul_comm]

/-- Read the twist in the original indices. The pinned matrix uses
reversed grades, so the common factor from the total weight is essential. -/
theorem reverse (s : Shape) (χ : Aˣ) (i : s.Wire) :
    χ.val ^ s.R * (χ⁻¹).val ^ s.grade i = χ.val ^ s.idx i := by
  rw [← s.grade_add_idx i, pow_add, mul_right_comm, ← mul_pow, Units.mul_inv, one_pow,
    one_mul]

end
end SectionConjecture.LogBound.TorusActions
