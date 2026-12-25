import SectionConjecture.LogBound.GridInputs.Thermal
import SectionConjecture.LogBound.ScheduleFields.Uniform

/-!
# Uniform displacement rates before all thermal choices

Section 23.8 and [M, K.3]. Extract the rate in the pinned
balance theorem before fixing any dyadic amplitude or accuracy.
-/

namespace SectionConjecture.LogBound.CalibratedSides

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec
open HodgeBounds HodgeBounds.ShearCalibration HodgeBounds.AnnularComparison
open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- The parameters fixed before a dyadic amplitude. The accuracy
of the three side estimates is deliberately absent. -/
structure Demand where
  T : Therm
  L : ℕ
  D : ℝ
  R : ℝ

/-- One rate per demand, valid for every matched input and
every later choice of the desired accuracy. -/
structure Toll [Digit] (p : Demand) where
  rate : ℝ → ℝ
  small : Tendsto rate atTop (𝓝 0)
  applies : ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop,
    ∀ (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
      [F.MatchedTemperature], F.k = k →
    ∀ η : ℝ, 0 < η → η ≤ δ → rate k ≤ δ * η →
      Balance F p.T p.L p.D p.R ε δ η

/-- The rate is extracted using the two edge estimates on the
same model as the grid calculation. -/
theorem supply [Digit] (p : Demand) : Nonempty (Toll p) := by
  have h := @balance_holds Portage.holds TabIsometry.holds Arena.Facts.holds
    H6Bound.holds SurfaceEnergy.JetCost.Amplification.holds DoubleLeakage.holds
    GridInputs.edge GridInputs.initial
  obtain ⟨rate, hs, ha⟩ := h p.T p.L p.D p.R
  exact ⟨rate, hs, ha⟩

end
end SectionConjecture.LogBound.CalibratedSides
