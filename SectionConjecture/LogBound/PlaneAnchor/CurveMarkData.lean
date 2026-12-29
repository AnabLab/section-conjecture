import SectionConjecture.LogBound.PlaneAnchor.CurveFibre
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Betti PeriodBounds.GeometricFamilies

/-- Apply at H.seat (H.loc s). The compactification has empty boundary. -/
theorem projective_curve_data [TracePurity] {A : Type} [CommRing A] (V : SchFT A)
    [Smooth V.π] [IsProjective V.π] [GeometricallyConnected V.π]
    (hd : ∀ x, V.π.rdim x = 1) (s : (Sp A).pt ℂ) :
    Compatible (Cell.single V) ∧ T2Space (V.pt s) ∧ PathConnectedSpace (V.pt s) ∧
      BettiRegular (V.pt s) ∧ finrank ℚ (cohom ℚ (V.pt s) 2) = 1 ∧
      Function.Injective (extendH ℤ ℚ (V.pt s) 2) := by
  have : IsProper V.π := IsProjective.isProper _
  exact ⟨Compatible.single (SnPair.compact V), smooth_curve_fibre V s hd⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
