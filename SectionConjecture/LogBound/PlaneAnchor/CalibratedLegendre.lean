module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreBranches
import all OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendrePeriods
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendrePolarization
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateLegendre
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreGrowth
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspTransvection
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Calibration
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-!
# A Legendre coefficient with its calibrated branches

Keep the witnesses of the period comparison through the construction of
the differential equation and the coefficient in OAI's LegendrePeriods
and LegendreExistence. This fixes the scale of the limiting invariant line.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.PlaneAnchor.LegendreScale

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily

/-- The same calibrated panel supplies the periods and the arithmetic
transports, as well as all the properties of the Legendre coefficient. -/
public theorem calibrated (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ (X : Panel 2 (line E).H Ix) (V : Coeff (line E).H Ix),
      BettiBranches X ∧ IsLegendre X ∧ Spec V ∧
      V.P = X.P ∧ V.toArithmeticSystem = X.toArithmeticSystem := by
  let cal := IteratedPeriods.Legendre.Geometry.CalibrationDictionary.holds
  let sol := IteratedPeriods.Legendre.LocalSolutions.holds
  obtain ⟨X, hs, hi, hb, br⟩ :=
    @has_panel BettiMarkingLaws.holds MarkedGeneratorLaws.holds GriffithsVariation.holds
      Cell.Frames.PeriodBC.assembled Cell.HBFinite.assembled cal E ‹_›
  have hx : IsLegendre X :=
    ⟨hs, hi, hb, br.det IteratedPeriods.Legendre.periodRecovery hs,
      fun s => orient sol cal.markings.pointwise (br.comp s),
      br.der sol cal.markings.pointwise⟩
  obtain ⟨V, good, ar, per, wt, gr⟩ := hx.coeff hx.moderate
  have := OAI.NumberTheory.Transcendence.Resolution.assembled
  refine ⟨X, V, br, hx, ⟨good, wt, gr, ?_, ?_⟩, per, ar⟩
  · exact LegendreFamily.cross good (ar.symm ▸ hx.hasTransvection)
  · simp_rw [per]
    exact hx.growth

end SectionConjecture.LogBound.PlaneAnchor.LegendreScale
