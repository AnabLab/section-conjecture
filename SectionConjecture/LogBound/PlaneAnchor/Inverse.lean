import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Holomorphic inversion up to the boundary

Every cofactor of a matrix is a determinant with one row replaced by
a constant. The determinant of a GL-valued family stays nonzero on the
entire closed disc, so division preserves continuity there.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Face

open Matrix Metric

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma diffContOnCl_det {s : Set ℂ} (A : ℂ → Matrix n n ℂ)
    (h : ∀ i j, DiffContOnCl ℂ (fun w => A w i j) s) :
    DiffContOnCl ℂ (fun w => (A w).det) s := by
  simp only [det_apply']
  constructor
  · exact DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul
      (DifferentiableOn.fun_finsetProd fun i _ => (h (σ i) i).differentiableOn)
  · exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => (h (σ i) i).continuousOn)

/-- The inverse of a GL-valued holomorphic family continuous on the closed
disc satisfies the same regularity entry by entry. -/
theorem diffContOnCl_inv (U : ℂ → GL n ℂ)
    (h : ∀ i j, DiffContOnCl ℂ (fun w => (U w).val i j) (ball (0 : ℂ) 1)) (i j : n) :
    DiffContOnCl ℂ (fun w => ((U w)⁻¹).val i j) (ball (0 : ℂ) 1) := by
  have hd := (diffContOnCl_det (fun w => (U w).val) h).inv
    (fun w _ => (isUnits_det_units (U w)).ne_zero)
  simp only [coe_units_inv, inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, adjugate_apply]
  refine hd.smul (diffContOnCl_det _ ?_)
  intro k l
  by_cases e : k = j
  · subst k
    simp only [updateRow_self]
    exact diffContOnCl_const
  · simp only [updateRow_ne e]
    exact h k l

end SectionConjecture.LogBound.PlaneAnchor.Face
