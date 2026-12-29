import SectionConjecture.LogBound.PlaneAnchor.PlaneBlock

/-!
# Pulling the plane Hom to the edge

The two factor markings come from the pass to the plane chart and its
composite with the Legendre pass. The same matrices therefore give a
link for the pullback of the Hom itself.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients

variable [Current] {J K D U : Hall} {n : Type} [Fintype n] [DecidableEq n]

/-- Read the edge link for the separate factors as a link for the pulled block. -/
theorem pull_link (X : Coeff J n) (R : Coeff K (Fin 2)) (f : Pass J K) (l : Pass U J)
    (e : Edge D.A U.A) (Y : Panel 2 D n)
    (h : Nonempty (Link e (block (X.pull l) (R.pull (f.comp l))) (Hom.id D) Y)) :
    Nonempty (Link e ((block X (R.pull f)).pull l) (Hom.id D) Y) := by
  obtain ⟨u⟩ := h
  have same : ((block X (R.pull f)).pull l).toArithmeticSystem =
      (block (X.pull l) (R.pull (f.comp l))).toArithmeticSystem := by
    simp only [block, Coeff.pull_toArithmeticSystem, Coeff.tensor_toArithmeticSystem,
      Coeff.dual_toArithmeticSystem, ArithmeticSystem.pull_tensor,
      ArithmeticSystem.pull_dual, ArithmeticSystem.pull_comp]
  refine ⟨⟨u.dR, u.filt, u.β, u.onto, ?_, u.cmp, ?_⟩⟩
  · rw [same]
    exact u.ar
  · rw [same]
    exact u.turn

end SectionConjecture.LogBound.PlaneAnchor
