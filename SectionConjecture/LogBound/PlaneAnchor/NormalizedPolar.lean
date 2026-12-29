import SectionConjecture.LogBound.PlaneAnchor.ProjectionCover

/-!
# Recovering the two partials from the normalized sheet

Use the same scalar in the vertical polynomial and in the column numerator.
The direction is x + s y and the convention for q is −F_x.
-/

set_option autoImplicit false
noncomputable section

attribute [local fun_prop] analyticAt_fst analyticAt_snd

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial

variable {R : Type} [CommRing R] (l s : R) (F : MvPolynomial (Fin 2) R)
    (φ : R →+* ℂ)

theorem normalized_eval (a y : ℂ) :
    (normalizedSlice l (shear s F) φ a).eval y =
      (φ l)⁻¹ * MvPolynomial.eval₂ φ ![a - φ s * y, y] F := by
  have e : normalizedSlice l (shear s F) φ a =
      C (φ l)⁻¹ * ((shear s F).map (mapRingHom φ)).map (evalRingHom a) := by
    rw [normalizedSlice, map_map]; rfl
  rw [e, eval_mul, eval_C, map_shear, eval_shear, MvPolynomial.eval₂_eq_eval_map]

theorem normalized_polar (x y : ℂ) :
    (normalizedSlice l (shear s F) φ (x + φ s * y)).derivative.eval y =
      (φ l)⁻¹ * (MvPolynomial.eval₂ φ ![x, y] (MvPolynomial.pderiv 1 F) +
        φ s * (-MvPolynomial.eval₂ φ ![x, y] (MvPolynomial.pderiv 0 F))) := by
  have e (a) : (normalizedSlice l (shear s F) φ a).derivative =
      normalizedSlice l (shear s (polar s F)) φ a := by
    rw [normalizedSlice, derivative_C_mul, derivative_map, derivative_shear]
    rfl
  rw [e, normalized_eval, add_sub_cancel_right, polar]
  rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, mul_neg,
    sub_eq_add_neg]

theorem normalized_analytic (z : ℂ × ℂ) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => (normalizedSlice l (shear s F) φ u.1).eval u.2) z := by
  simp only [normalized_eval]
  apply analyticAt_const.mul
  induction F using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C]; exact analyticAt_const
  | add f g hf hg => simp only [MvPolynomial.eval₂_add]; exact hf.add hg
  | mul_X f i h =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    apply h.mul
    fin_cases i <;> simp <;> fun_prop

end SectionConjecture.LogBound.PlaneAnchor.Comb
