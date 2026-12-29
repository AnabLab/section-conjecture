import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws

/-!
# One ordinary matrix for a family of formal arcs

For #2721, StandardTree item 1. The connection and adapted frame have entries
over a fixed rational algebra. The result is uniform over specializations of
that algebra into fields, including specializations with a kernel.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot
open scoped PowerSeries
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-- One invertible ordinary matrix specializes to the actual transported frames
on all fibres of this chart. The frame must be invertible at the origin over R. -/
theorem exists_arc_matrix {R n : Type} [CommRing R] [Algebra ℚ R] [Fintype n] [DecidableEq n]
    (ω G : Matrix n n R⟦X⟧) (e : n → ℤ) (hG : IsUnit G) :
    ∃ A : Matrix n n R⟦X⟧, IsUnit A ∧
      ∀ {K : Type} [Field K] (ψ : R →+* K),
        (⟨ω.map (PowerSeries.map ψ), G.map (PowerSeries.map ψ), e⟩ :
          FormalTransport K n).M = A.map (PowerSeries.map ψ) := by
  open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems in
  obtain ⟨P, ⟨hP0, hPd⟩, -⟩ := IVP.solve ω (1 : Matrix n n R)
  refine ⟨P * G, ?_, fun {K} _ ψ => ?_⟩
  · have hP : IsUnit P := by
      rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
        ← Matrix.isUnit_iff_isUnit_det, RingHom.mapMatrix_apply, hP0]
      exact isUnit_one
    exact hP.mul hG
  · have : CharZero K := charZero_of_injective_ringHom (ψ.comp (algebraMap ℚ R)).injective
    let W : FormalTransport K n := ⟨ω.map (PowerSeries.map ψ), G.map (PowerSeries.map ψ), e⟩
    have dmap (f : R⟦X⟧) : PowerSeries.derivative (R := K) (PowerSeries.map ψ f) =
        PowerSeries.map ψ (PowerSeries.derivative (R := R) f) := by
      ext k
      simp [PowerSeries.coeff_derivative]
    have hWP : W.P = P.map (PowerSeries.map ψ) := by
      open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems in
      refine IVP.unique (B := W.ω) W.ode ?_ ?_
      · have hd : (P.map (PowerSeries.map ψ)).map (PowerSeries.derivative (R := K)) =
            (P.map (PowerSeries.derivative (R := R))).map (PowerSeries.map ψ) :=
          Matrix.ext fun a b => dmap _
        rw [hd, hPd, Matrix.map_mul]
      · have hc : (P.map (PowerSeries.map ψ)).map PowerSeries.constantCoeff =
            (P.map PowerSeries.constantCoeff).map ψ := by
          refine Matrix.ext fun a b => ?_
          rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff_apply]
        rw [W.init, hc, hP0, Matrix.map_one _ ψ.map_zero ψ.map_one]
    change W.P * W.G = _
    rw [hWP, Matrix.map_mul]

end SectionConjecture.LogBound.SeedCategory.Pivot
