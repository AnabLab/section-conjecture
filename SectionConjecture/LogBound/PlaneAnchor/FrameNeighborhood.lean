import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Global
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs

/-!
# Betti and de Rham bases at the same rank over a principal open

For the incidence panels in C2.16a–19 of #2721. The rank is fixed before
the pass. The de Rham basis is taken on its actual cartesian pullback.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies

variable {H : Hall}

/-- Apply on the incidence source in degree zero, and on the reduced and
pointed cones in degree one. Invert the product of the three denominators.
The cartesian legs must be those of the actual spread. -/
theorem frame_neighborhood (X : Cell (SchFT H.A)) (i : ℤ)
    (sm : ∀ j, Smooth (X.X j).π) (pr : ∀ j, IsProjective (X.X j).π) :
    ∃ (n : ℕ) (r : H.A), H.eval H.zero r ≠ 0 ∧
      ∀ {J : Hall} (f : Pass J H), IsUnit (f.ψ r) →
        ∀ {Y : Cell (SchFT J.A)} (u : Along Y X (Sp.map f.ψ)), u.IsCart →
          Nonempty (Basis (Fin n) ℚ (Y.HB (J.seat (J.loc J.zero)) ℚ i)) ∧
          Nonempty (Basis (Fin n) J.A (Y.HN i)) := by
  have := BettiMarkingLaws.holds
  have := CohomologyFiberLaws.holds
  have h := GradedPolarizationLaws.compact X sm pr
  obtain ⟨n, m, -⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid h) i
  obtain ⟨r, hr, basis⟩ := (h.bundle i).local_basis (H.eval H.zero) (m.b H.zero)
  refine ⟨n, r, hr, ?_⟩
  intro J f unit Y u cart
  obtain ⟨k, -⟩ := BettiMarkingLaws.pull m f u cart
  exact ⟨⟨k.b J.zero⟩, basis cart unit⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative
