import SectionConjecture.LogBound.GridInputs.Decay

/-!
# Theta comparison and conservation for the thermal grids

Appendix A, [A, F.16 and G.4–6] and §23.8.
Each seed on a thermal batch is tested on the same level-three
model. We use the pinned heat argument on the full batch and
the sweep theorem for the canonical pair gauge.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec
open SweepEstimates
open HodgeBounds HodgeBounds.ShearCalibration
open HodgeBounds.AnnularComparison

/-- The frame hypotheses for the cusp comparison. -/
theorem frames : Noon.ActivationFrameLaws :=
  @Noon.ActivationFrameLaws.of_prerequisites Arena.Facts.holds DigitBand.CropLaw.holds
    StateSpace.CoreFacts.holds AmbientSpace.AmbientFacts.holds QueryActionLaws.holds
    CuspComparison.Glow.holds Postmark.holds

/-- The estimate of [A, §F] for these frames. -/
theorem cusp : Noon.HodgeEstimate :=
  @Noon.HodgeEstimate.of_prerequisites Lamp.CuspTransport.holds Triad.holds
    ThetaGates.TorusGridLaws.holds ThetaGates.LatticeExcursions.holds frames

/-- The tensor powers in the comparison have the same height
and phase tests as the original seed. -/
theorem preliminary : Dawn :=
  @Dawn.of_prerequisites Stamp.Press.holds StateSpace.TensorFacts.holds
    ArenaPricing.holds StateCosts.holds Lamp.CuspTransport.holds Noon.Pipes.holds cusp

/-- The theta estimate on all activated seeds before choosing
a grid interval. -/
theorem heat : ThetaConsequence :=
  Steam.thetaConsequence_holds
    (@Steam.of_prerequisites Boiler.holds QueryActionLaws.holds preliminary
      CuspComparison.Glow.holds)

/-- One model works for every interval and scale. -/
theorem modular : Nonempty LevelThreeModel :=
  @Ballast.reef Keel.holds Hull.holds CuspAreaBounds.holds

/-- The cheap-edge conservation law before any arithmetic
specialization. -/
theorem conserved : Conservation :=
  conservation_holds Compass.holds

/-- The rank-two transport used for [A, §G.9] on the thermal
sequence, with the two edge estimates proved in `Decay`. -/
theorem rank : RankTwoMonodromy.GridTransport := by
  have balance := @balance_holds Portage.holds TabIsometry.holds Arena.Facts.holds
    H6Bound.holds SurfaceEnergy.JetCost.Amplification.holds DoubleLeakage.holds edge initial
  have calibration := @shortCalibration_holds GlobalRecentering.holds Primed.holds
    Guarded.holds Arena.Facts.holds Expo.FinitePricing.holds ArenaPricing.holds
    CoverDepthLaw.holds Hoist.holds Hull.holds Jet.Anchorage.holds Jet.Harbors.holds
    Jet.SquareFrame.holds Jet.EdgeShort.holds Jet.LoopError.holds negativeDrift_holds balance
  have localBound := @rankBound_holds Guarded.holds Ideals.holds Arena.Facts.holds calibration
  exact @RankTwoMonodromy.GridTransport.of_prerequisites FullBand.Core.holds
    ArenaPricing.holds Expo.FinitePricing.holds CoverDepthLaw.holds Vec.Meter.holds Mission.holds
    StateSpace.TensorFacts.holds StateSpace.CoreLaw.holds StateCosts.holds Keel.holds Hull.holds
    Rudder.holds (@rankEstimate_holds Arena.Facts.holds localBound) Helm.Four.holds

end
end SectionConjecture.LogBound.GridInputs
