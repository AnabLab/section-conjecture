import SectionConjecture.LogBound.PlaneAnchor.AdjointDegree
import SectionConjecture.LogBound.PlaneAnchor.JoinedAdjoints
import SectionConjecture.LogBound.PlaneAnchor.NodalForm

/-!
# The affine equation of a nodal form

Dehomogenize a nodal form in the chart Z = 1. The equation is nonzero, its
singular points are ordinary double points without a vertical tangent, and it
vanishes on the joining line as soon as the form does.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial Adjoint PlaneTest

section

variable {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)

/-- Read the affine polynomial at the point with homogeneous vector `![y, 1, x]`. -/
theorem eval_affine (z : Fin 2 → R) : eval z (dehom P) = eval ![z 1, 1, z 0] P := by
  have h : (eval z).comp dehom = eval ![z 1, 1, z 0] := by
    ext j
    · simp [dehom]
    · fin_cases j <;> simp [dehom]
  exact DFunLike.congr_fun h P

theorem pderiv_x_dehom : pderiv 0 (dehom P) = dehom (pderiv 2 P) :=
  affine_partial P _ 2 0 (by intro i; fin_cases i <;> simp [pderiv_X])

theorem pderiv_y_dehom : pderiv 1 (dehom P) = dehom (pderiv 0 P) :=
  affine_partial P _ 0 1 (by intro i; fin_cases i <;> simp [pderiv_X])

/-- A form without pure terms in the other two variables vanishes on the joining line. -/
theorem eval_dehom_line {d : ℕ} (a : Terms d → R) (ha : ∀ t, t.val 0 = 0 → a t = 0) (x : R) :
    eval ![x, 0] (dehom (form a)) = 0 := by
  rw [← onJoining_eval, onJoining_dehom, onJoining_form a ha, Polynomial.eval_zero]

end

variable {d : ℕ} {N : Type} {a : Terms d → ℂ} {v : N → Fin 3 → ℂ}

theorem NodalForm.dehom_ne_zero (h : NodalForm a v) (hd : 0 < d) : dehom (form a) ≠ 0 :=
  ne_zero_iff.mpr
    ⟨_, (adjoint_degree hd (form a) (homogeneous a) (h.monic.trans_ne one_ne_zero)).2.1⟩

/-- The singular points of the affine equation are ordinary double points, and neither
tangent is vertical. -/
theorem NodalForm.ordinary (h : NodalForm a v) (z : Fin 2 → ℂ)
    (hz : eval z (dehom (form a)) = 0) (hx : eval z (pderiv 0 (dehom (form a))) = 0)
    (hy : eval z (pderiv 1 (dehom (form a))) = 0) :
    let D := fun i j => eval z (pderiv i (pderiv j (dehom (form a))))
    D 1 1 ≠ 0 ∧ D 1 1 * D 0 0 - (D 1 0) ^ 2 ≠ 0 := by
  simp only [pderiv_x_dehom, pderiv_y_dehom, eval_affine] at hz hx hy ⊢
  obtain ⟨e, he⟩ := h.off _ _ hz hy hx
  exact he ▸ (h.node e).2.2.2

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
