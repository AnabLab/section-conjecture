import SectionConjecture.LogBound.PlaneAnchor.CurveOrigin
import SectionConjecture.LogBound.PlaneAnchor.LineOrigin
import SectionConjecture.LogBound.PlaneAnchor.FibreDimension
import SectionConjecture.LogBound.PlaneAnchor.MarkedLine

/-!
# The normalized components at the same cut

In trperiod, Lemma `lem:gen`, read each dimension at the generic point
of the spread, then use the corresponding branch at P and connectedness
of the fibres to transport the dimension to the chosen cut.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Smoothing
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems GeometricFamilies Betti

variable [BettiMarkingLaws] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)

/-- The fibre of the normalization of the original curve. -/
theorem Restriction.component_dimension (x : J.Pt) :
    PathConnectedSpace (r.I.C.pt (J.seat x)) ∧ PureDim (r.I.C.pt (J.seat x)) 1 := by
  have : IsProper r.I.C.π := IsProjective.isProper _
  have conn := (connected_marks r.I.C
    (BettiMarkingLaws.solid (Compatible.single (SnPair.compact r.I.C))) x).1
  exact ⟨conn, dimension_along_section r.I.C r.I.P (curve_origin r)⟩

/-- The line has no degree-one component rows at the chosen point. -/
theorem Restriction.joining_dimension [Cell.HBFinite] [TracePurity] (x : J.Pt) :
    PathConnectedSpace (r.I.J.pt (J.seat x)) ∧ PureDim (r.I.J.pt (J.seat x)) 1 ∧
      Subsingleton (cohom ℚ (r.I.J.pt (J.seat x)) 1) := by
  have : Smooth r.I.J.π := r.l.smooth_π
  have : IsProjective r.I.J.π := IsProjective.of_isPullback r.l.pb inferInstance
  have : IsProper r.I.J.π := IsProjective.isProper _
  have := r.I.J.π.compactSpace_an (J.seat (J.loc J.zero))
  obtain ⟨e⟩ := line_origin r
  obtain ⟨conn, sub⟩ := line_at_mark r.I.J
    (BettiMarkingLaws.solid (Compatible.single (SnPair.compact r.I.J))) e x
  have := projective_line_one.1
  have := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have dim : PureDim (CP (Fin 2)) 1 := by simpa [Nat.card_eq_fintype_card] using CP.pureDim (Fin 2)
  have := CManifold.metrizableSpace_of_lindelof (CP (Fin 2))
  exact ⟨conn, dimension_along_section r.I.J r.I.jP
    (dimension_of_curve r.I.J .manifold dim e), sub⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
