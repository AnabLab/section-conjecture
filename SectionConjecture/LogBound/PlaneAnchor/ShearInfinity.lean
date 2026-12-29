import OAI.AlgebraicGeometry.PlaneCurves.Forms
import OAI.AlgebraicGeometry.AbhyankarSathaye.NonCoordinate
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination

/-!
# Simple intersections at infinity under a horizontal shear

Part of #2920, Prefix II. In the coordinates `[Y, Z, X]` the shear `x ↦ x + s y` replaces a
plane equation `F` by `G(Y, Z, X) = F(Y, Z, X - s Y)`. If the new projection centre
`[1, 0, -s]` is off the curve, `G` still has a nonzero leading coefficient and every
intersection of the new curve with the line at infinity `Z = 0` stays simple.

At a root `y` put `t = 1 - s y`. If `t = 0`, the old leading coefficient would vanish.
Otherwise homogeneity moves the old simplicity condition from `[y/t, 0, 1]` to `[y, 0, t]`,
and Euler's relation `y F₀ + t F₂ = 0` there gives `t (F₀ - s F₂) = F₀`. The derivative of
`G` comes from the polynomial chain rule of openai/math.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open MvPolynomial

/-- A change of horizontal coordinate preserves simple intersection at infinity
when the new projection centre is off the curve. Coordinate order is [Y,Z,X]. -/
theorem shear_infinity {d : ℕ} (F : MvPolynomial (Fin 3) ℂ) (hom : F.IsHomogeneous d)
    (lead : eval ![1, 0, 0] F ≠ 0)
    (inf : ∀ y : ℂ, eval ![y, 0, 1] F = 0 → eval ![y, 0, 1] (pderiv 0 F) ≠ 0)
    (s : ℂ) (hs : eval ![1, 0, -s] F ≠ 0) :
    let G := eval₂ C ![X 0, X 1, X 2 - C s * X 0] F
    eval ![1, 0, 0] G ≠ 0 ∧
      ∀ y : ℂ, eval ![y, 0, 1] G = 0 → eval ![y, 0, 1] (pderiv 0 G) ≠ 0 := by
  intro G
  have hG : G = eval₂ C (![X 0, X 1, X 2 - C s * X 0] : Fin 3 → MvPolynomial (Fin 3) ℂ) F :=
    rfl
  -- Evaluating after the shear is evaluating at the sheared point.
  have ev (y z : ℂ) (P : MvPolynomial (Fin 3) ℂ) :
      eval ![y, 0, z] (eval₂ C ![X 0, X 1, X 2 - C s * X 0] P) =
        eval ![y, 0, z - s * y] P := by
    have hv : (![y, 0, z - s * y] : Fin 3 → ℂ) =
        fun k => eval ![y, 0, z]
          ((![X 0, X 1, X 2 - C s * X 0] : Fin 3 → MvPolynomial (Fin 3) ℂ) k) := by
      ext k
      fin_cases k <;> simp
    rw [hv]
    induction P using MvPolynomial.induction_on with
    | C a => simp only [eval₂_C, eval_C]
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p k hp => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, hp]
  -- The chain rule: `∂G/∂Y = F₀ - s F₂` at the sheared point.
  have dG (y z : ℂ) : eval ![y, 0, z] (pderiv 0 G) =
      eval ![y, 0, z - s * y] (pderiv 0 F) - s * eval ![y, 0, z - s * y] (pderiv 2 F) := by
    have chain := OAI.AbhyankarSathaye.polynomial_chain_rule
      (aeval (R := ℂ) (![X 0, X 1, X 2 - C s * X 0] : Fin 3 → MvPolynomial (Fin 3) ℂ)) F 0
    simp only [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, Fin.sum_univ_three, eval₂_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at chain
    have d₁ : pderiv 0 (X 1 : MvPolynomial (Fin 3) ℂ) = 0 := pderiv_X_of_ne (by decide)
    have d₂ : pderiv 0 (X 2 : MvPolynomial (Fin 3) ℂ) = 0 := pderiv_X_of_ne (by decide)
    rw [hG, chain, map_sub, pderiv_C_mul, pderiv_X_self, d₁, d₂]
    simp only [map_add, map_sub, map_mul, map_one, map_zero, eval_C, ev]
    ring
  refine ⟨?_, fun y hy => ?_⟩
  · -- The new leading coefficient is the old equation at the new centre.
    rw [hG, ev]
    simpa using hs
  · have h0 : eval ![y, 0, 1 - s * y] F = 0 := by rwa [hG, ev] at hy
    rw [dG]
    by_cases ht : 1 - s * y = 0
    · -- Then `y ≠ 0`, and the old leading coefficient would vanish.
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp at ht
      have hw : (fun k => y * (![1, 0, 0] : Fin 3 → ℂ) k) = ![y, 0, 1 - s * y] := by
        rw [ht]
        ext k
        fin_cases k <;> simp
      have hscale := OAI.Nagata.W16.homogeneous_eval_scale hom ![1, 0, 0] y
      rw [hw, h0] at hscale
      exact absurd ((mul_eq_zero.mp hscale.symm).resolve_left (pow_ne_zero _ hy0)) lead
    · -- Move the old simplicity condition from `[y/t, 0, 1]` to `[y, 0, t]`.
      have hw : (fun k => (1 - s * y) * (![y / (1 - s * y), 0, 1] : Fin 3 → ℂ) k) =
          ![y, 0, 1 - s * y] := by
        ext k
        fin_cases k
        · show (1 - s * y) * (y / (1 - s * y)) = y
          exact mul_div_cancel₀ y ht
        · simp
        · simp
      have hscale := OAI.Nagata.W16.homogeneous_eval_scale hom
        ![y / (1 - s * y), 0, 1] (1 - s * y)
      have hscale₀ := OAI.Nagata.W16.homogeneous_eval_scale (hom.pderiv (i := 0))
        ![y / (1 - s * y), 0, 1] (1 - s * y)
      rw [hw, h0] at hscale
      rw [hw] at hscale₀
      have hu : eval ![y / (1 - s * y), 0, 1] F = 0 :=
        (mul_eq_zero.mp hscale.symm).resolve_left (pow_ne_zero _ ht)
      have hd : eval ![y, 0, 1 - s * y] (pderiv 0 F) ≠ 0 := by
        rw [hscale₀]
        exact mul_ne_zero (pow_ne_zero _ ht) (inf _ hu)
      -- Euler's relation at `[y, 0, t]`.
      have euler := congrArg (eval ![y, 0, 1 - s * y]) hom.sum_X_mul_pderiv
      simp only [Fin.sum_univ_three, map_add, map_mul, eval_X, map_nsmul, h0, smul_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons] at euler
      intro h
      apply hd
      linear_combination (1 - s * y) * h + s * euler

end SectionConjecture.LogBound.PlaneAnchor.Comb
