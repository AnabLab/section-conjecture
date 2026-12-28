import SectionConjecture.LogBound.PlaneAnchor.MinorJacobian
import SectionConjecture.LogBound.PlaneAnchor.MinorEvaluation
import SectionConjecture.LogBound.PlaneAnchor.EmbeddedSmooth
import SectionConjecture.LogBound.PlaneAnchor.PlaneNewton

/-!
# Smoothness of the projective family on the partial derivative open

Specialize the very same determinant at each residue field and lift the
resulting projective coordinates. This argument works over the whole open.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {d : ℕ}
  (A : Plain E (Terms d))

/-- Smoothness for the family used in both the link and the loop computation. -/
theorem smooth_universal (hd : 3 ≤ d) (ht : A.poly = test d E) :
    Smooth (universal A).π := by
  let : IsNoetherianRing A.A := Algebra.FiniteType.isNoetherianRing E A.A
  have eqn : (model A.X).Equations (fun _ : Unit => form A.X) :=
    (PSpace.Embedded.exists_equations (fun _ : Unit => form A.X)
      (fun _ => ⟨d, homogeneous A.X⟩)).choose_spec
  apply smooth_plane_of_lift (model A.X) (form A.X) eqn
  intro R B _ _ _ _ q _ hq h₂ f v hv he
  refine lift_plane_zero _ ?_ q hq h₂ f v hv he
  intro K _ g u hu _
  have h := (A.unit.map g).ne_zero
  rw [A.alg_apply, ht, aeval_def, eval₂_comp_left, eval₂_test] at h
  rw [map_form]
  exact minor_nonsingular hd _ (homogeneous _) h u hu

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
