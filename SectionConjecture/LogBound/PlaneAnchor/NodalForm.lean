import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

/-- Ordinary finite double points with neither tangent vertical.
The two affine variables are x (index 2) and y (index 0). -/
def ordinaryAt (F : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) : Prop :=
  let D (i j : Fin 3) := eval v (pderiv i (pderiv j F))
  eval v F = 0 ∧ eval v (pderiv 0 F) = 0 ∧ eval v (pderiv 2 F) = 0 ∧
    D 0 0 ≠ 0 ∧ D 0 0 * D 2 2 - (D 0 2) ^ 2 ≠ 0

/-- The list of nodes in the chart Z = 1 and simple intersection with Z = 0. -/
structure NodalForm {d : ℕ} {N : Type} (a : Terms d → ℂ) (v : N → Fin 3 → ℂ) : Prop where
  monic : eval ![1, 0, 0] (form a) = 1
  infinity : ∀ y : ℂ, eval ![y, 0, 1] (form a) = 0 →
    eval ![y, 0, 1] (pderiv 0 (form a)) ≠ 0
  affine : ∀ e, v e 1 = 1
  node : ∀ e, ordinaryAt (form a) (v e)
  off : ∀ x y : ℂ, eval ![y, 1, x] (form a) = 0 →
    eval ![y, 1, x] (pderiv 0 (form a)) = 0 → eval ![y, 1, x] (pderiv 2 (form a)) = 0 →
    ∃ e, v e = ![y, 1, x]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
