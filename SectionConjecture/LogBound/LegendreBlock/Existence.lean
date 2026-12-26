import SectionConjecture.LogBound.LegendreBlock.Logarithmic
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendrePeriods
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendrePolarization
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateLegendre
import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreRecovery
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Calibration
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-!
# A Legendre panel in its original frame

Keep the panel with its differential equation when choosing the
polarization. Both pullbacks below use this one choice.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open OAI.NumberTheory.Transcendence

/-- Retain the period identity and the arithmetic identification
when passing from the Legendre panel to its polarized coefficient. -/
theorem model_exists (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    Nonempty (Model E) := by
  obtain ⟨X, h⟩ := @exists_legendreSystem
    PeriodBounds.GeometricFamilies.BettiMarkingLaws.holds
    PeriodBounds.GeometricFamilies.MarkedGeneratorLaws.holds
    PeriodBounds.GeometricFamilies.GriffithsVariation.holds
    Cell.Frames.PeriodBC.assembled Cell.HBFinite.assembled
    IteratedPeriods.Legendre.Geometry.CalibrationDictionary.holds
    IteratedPeriods.Legendre.periodRecovery IteratedPeriods.Legendre.LocalSolutions.holds E ‹_›
  obtain ⟨V, g, r, p, w, f⟩ := h.coeff h.moderate
  exact ⟨X, h, V, g, r, p, w, f⟩

end SectionConjecture.LogBound.LegendreBlock
