import SectionConjecture.LogBound.PlaneAnchor.StripPlane

/-!
# Projecting the short cuts and the rotated cuts

At the top of each bridge it suffices to know the polynomial evaluations
of the continuous lift. The face route can be represented by any homotopic
path. In particular the rotation uses the constant face path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open CurveAnchor MvPolynomial Filter
open scoped unitInterval Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {A : AffineChart E} {z : ι → A.A} {F : MvPolynomial (Option τ) A.A}
    (P : PlaneChart A z F) {D U : Hall} {e : Edge D.A U.A}
    {x y : D.Pt} {p : Path x y}

/-- Apply the same projection to the family of short bridges and to
the chosen lifts. This supplies the path input of `strip_transport`
and, on setting `b = turned a`, of `Patch.inertia`. -/
theorem follows_on_cuts [Current] (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)
    (f : Pass U P.star.U.H) (g : P.Y.A →+* e.A)
    (proj : f.ψ.comp P.star.loc.ψ = e.loc.comp g)
    (r : D.Route x y) (hr : D.sail ⟦p⟧ = r)
    (l : I × I → e.A →+* ℂ)
    (cuts : ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t, ∃ u : I → Ray e.A,
      Bridge e p u ∧ u 0 = (cut a t ht).ray ∧ u 1 = (cut b t ht).ray ∧
      ∀ i, (u i).point 1 = l (i, t))
    (m : I → I → P.star.U.H.Mark)
    (top : ∀ᶠ t in 𝓝[>] (0 : I), Continuous (m t) ∧ ∀ i,
      P.coords (P.star.U.H.loc (m t i)) = (l (i, t)).comp (g.comp P.p.toRingHom)) :
    ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
      Follows P.star.U.H (f.sendLift _ _ ((cut a t ht).up (cut b t ht) r)) (m t) := by
  filter_upwards [cuts, top] with t hc hm ht
  obtain ⟨u, h, ha, hb, he⟩ := hc ht
  rw [← hr]
  apply P.follows _ _ f g proj h ha hb _ hm.1
  intro i
  rw [he]
  exact hm.2 i

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
