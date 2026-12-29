import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.AlgebraicGeometry.ZilberPink.Coefficients

/-- Use one paid list of monomials in the projected abscissa and the ordinate.
Normalize by the same leading coefficient as the vertical equation. -/
theorem paid_numerator {R T : Type} [CommRing R] {g : Growth T}
    (x : T → R →+* ℂ) (mark : ∀ a, g.Bound (fun t => x t a))
    (l s : R) (cost : g.Bound (fun t => (x t l)⁻¹))
    (A : MvPolynomial (Fin 2) R) :
    ∃ (J : Type) (inst : Fintype J) (a : J → T → ℂ) (r k : J → ℕ),
      (∀ j, g.Bound (a j)) ∧ ∀ (t : T) (u v : ℂ),
        (∑ j, a j t * u ^ r j * v ^ k j) =
          (x t l)⁻¹ * MvPolynomial.eval₂ (x t) ![u - x t s * v, v] A := by
  classical
  let shear : Fin 2 → MvPolynomial (Fin 2) R :=
    ![MvPolynomial.X 0 - MvPolynomial.C s * MvPolynomial.X 1, MvPolynomial.X 1]
  let B := MvPolynomial.eval₂Hom MvPolynomial.C shear A
  refine ⟨B.support, inferInstance, fun j t => (x t l)⁻¹ * x t (B.coeff j),
    fun j => j.val 0, fun j => j.val 1, ?_, ?_⟩
  · intro j
    exact cost.mul (mark (B.coeff j))
  · intro t u v
    have hEval : B.eval₂ (x t) ![u, v] =
        A.eval₂ (x t) ![u - x t s * v, v] := by
      change MvPolynomial.eval₂ (x t) ![u, v] (MvPolynomial.eval₂ MvPolynomial.C shear A) = _
      rw [← MvPolynomial.eval₂_assoc]
      congr 1
      funext i
      fin_cases i <;> simp [shear]
    rw [← hEval, MvPolynomial.eval₂_eq', Finset.mul_sum, ← Finset.sum_coe_sort B.support]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]

end SectionConjecture.LogBound.PlaneAnchor.Comb
