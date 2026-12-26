/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.ChartIntegral
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Relative differentials of a plane equation

Differentiate the equation in the relative de Rham complex of the chart.
When the partial derivatives generate the unit ideal this constructs the
normalized form used in the chart integrals.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Geo LogFam

variable {R : Type} [CommRing R]

/-- Chain rule in relative one-forms for two coordinates over a base ring. -/
theorem dx₁_plane_eval {B : Type} [CommRing B] (f : R →+* B) (x y : B)
    (F : MvPolynomial (Fin 2) R) :
    (rd f).dx₁ (eval₂Hom f ![x, y] F) =
      eval₂Hom f ![x, y] (pderiv 0 F) • (rd f).dx₁ x +
      eval₂Hom f ![x, y] (pderiv 1 F) • (rd f).dx₁ y := by
  have h : (rd f).dx (eval₂Hom f ![x, y] F) =
      eval₂Hom f ![x, y] (pderiv 0 F) • (rd f).dx x +
      eval₂Hom f ![x, y] (pderiv 1 F) • (rd f).dx y := by
    induction F using MvPolynomial.induction_on with
    | C r =>
      rw [eval₂Hom_C, pderiv_C, pderiv_C, map_zero, zero_smul, zero_smul, add_zero]
      exact Diff.over_dx ..
    | add F G hF hG =>
      simp only [map_add, hF, hG, add_smul]
      ac_rfl
    | mul_X F i hF =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval₂Hom_X',
        Diff.dx_mul, hF, smul_add, add_smul, mul_smul]
      fin_cases i <;> simp <;> ac_rfl
  simpa only [map_add, map_smul, Diff.gen_dx] using congrArg (rd f).gen h

variable (V : SchFT R) (x y : Γ(V.X, ⊤)) (F : MvPolynomial (Fin 2) R)

/-- Evaluation on the chart, with constants pulled back along the structure map. -/
abbrev planeEval : MvPolynomial (Fin 2) R →+* Γ(V.X, ⊤) :=
  eval₂Hom (Sp.adj V.π) ![x, y]

/-- The two coordinate differentials satisfy the differentiated plane equation. -/
theorem plane_relation (hF : planeEval V x y F = 0) :
    planeEval V x y (pderiv 0 F) • (rd (Sp.adj V.π)).dx₁ x +
    planeEval V x y (pderiv 1 F) • (rd (Sp.adj V.π)).dx₁ y = 0 := by
  exact (dx₁_plane_eval (Sp.adj V.π) x y F).symm.trans
    ((congrArg (rd (Sp.adj V.π)).dx₁ hF).trans (map_zero _))

/-- The normalized form dx/F_y = -dy/F_x on a plane chart. -/
theorem plane_generator_of_equation (hF : planeEval V x y F = 0)
    (cop : IsCoprime (planeEval V x y (pderiv 0 F)) (planeEval V x y (pderiv 1 F))) :
    ∃! w : (rd (Sp.adj V.π)).cdga.Piece 1,
      (rd (Sp.adj V.π)).dx₁ x = planeEval V x y (pderiv 1 F) • w ∧
      (rd (Sp.adj V.π)).dx₁ y = (-planeEval V x y (pderiv 0 F)) • w := by
  apply plane_generator cop.symm.neg_right
  rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
  exact plane_relation V x y F hF

/-- In the normalized differential the numerator of dH is the Jacobian
determinant of (H,F), evaluated on the same chart. -/
theorem plane_exact (w : (rd (Sp.adj V.π)).cdga.Piece 1)
    (hx : (rd (Sp.adj V.π)).dx₁ x = planeEval V x y (pderiv 1 F) • w)
    (hy : (rd (Sp.adj V.π)).dx₁ y = (-planeEval V x y (pderiv 0 F)) • w)
    (H : MvPolynomial (Fin 2) R) :
    (rd (Sp.adj V.π)).dx₁ (planeEval V x y H) =
      planeEval V x y (pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F) • w := by
  unfold planeEval
  rw [dx₁_plane_eval, hx, hy, map_sub, map_mul, map_mul, sub_smul, mul_smul, mul_smul,
    neg_smul, smul_neg, sub_eq_add_neg]

/-- An exact ring form dies in the affine cohomology used for columns. -/
theorem Column.ringClass_dx₁ {H : Hall} (V : SchFT H.A) (f : Γ(V.X, ⊤)) :
    Column.ringClass V ((rd (Sp.adj V.π)).dx₁ f) = 0 := by
  let D := rd (Sp.adj V.π)
  have e : D.dx₁ f = D.cdga.cx.d (show (0 : ℤ) + 1 = 1 from rfl) (D.base f) :=
    (D.diff_base f).symm
  rw [Column.ringClass, e, ← Cx.Hom.comm, ← Cx.Hom.comm, Cx.cl_d, map_zero]

end SectionConjecture.LogBound.PlaneTest
