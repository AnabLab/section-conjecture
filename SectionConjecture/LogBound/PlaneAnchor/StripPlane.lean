import SectionConjecture.LogBound.PlaneAnchor.StripRoute
import SectionConjecture.LogBound.PlaneAnchor.StripLocation

/-!
# Projection of a strip to the pointed plane chart

To check the path in the punctured plane chart one can evaluate just
the polynomials at the upper boundary of the ambient family. Uniqueness
through the two localizations gives the full point of the open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open MvPolynomial CurveAnchor
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {A : AffineChart E} {z : ι → A.A} {F : MvPolynomial (Option τ) A.A}
    (P : PlaneChart A z F) {D U : Hall} {e : Edge D.A U.A}
    {x y : D.Pt} {p : Path x y} {l : I → Ray e.A}

/-- The chosen projection may include any change of marking on the open.
Its ambient ring map determines the path of the underlying points. -/
theorem follows [Current] (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)
    (f : Pass U P.star.U.H) (g : P.Y.A →+* e.A)
    (proj : f.ψ.comp P.star.loc.ψ = e.loc.comp g)
    (h : Bridge e p l) (ha : l 0 = a.ray) (hb : l 1 = b.ray)
    (m : I → P.star.U.H.Mark) (cm : Continuous m)
    (eval : ∀ i, P.coords (P.star.U.H.loc (m i)) =
      ((l i).point 1).comp (g.comp P.p.toRingHom)) :
    Follows P.star.U.H (f.sendLift _ _ (a.up b (D.sail ⟦p⟧))) m := by
  apply h.follows_at a b f ha hb m cm
  intro i v hv
  apply P.star.surj
  rw [RingHom.comp_assoc, proj, ← RingHom.comp_assoc, hv]
  let := P.p.toRingHom.toAlgebra
  have := P.away
  apply IsLocalization.ringHom_ext (Submonoid.powers F)
  exact (eval i).symm

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
