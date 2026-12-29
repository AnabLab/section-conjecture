import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.DetectorData
import OAI.AlgebraicGeometry.ZilberPink.Period.Retract

/-!
# One marked sector for scalar detection

For #2721, step 6c. Choose one sector marking above the given point
before the two flag comparisons. Its evaluation of every coefficient
agrees with the original one. No equality of period matrices is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection Period
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems

/-- One depth suffices at this mark. It need not work on other fibres. -/
theorem sector_mark [Tangent.Current] {X : SystemData} {n : FI}
    {Y : HodgeEstimate n} {w : DetectorData X Y} {m d k : ℕ}
    {s : X.X.H.Mark} (good : X.X.Good) (bounds : w.SatisfiesBounds m d k s) :
    ∃ (t : X.X.H.Mark) (u : ℝ), X.X.Here t ∧ X.X.H.eval t = X.X.H.eval s ∧
      Y.Ready (w.j.lift t) u := by
  -- A mark in a sector above the place of `s`, with the same underlying point.
  obtain ⟨t, here, place⟩ := good.exists_here (X.X.place_mem_base s)
  have loc : X.X.H.loc t = X.X.H.loc s := good.isEmbedding_coords.injective place
  have eval : X.X.H.eval t = X.X.H.eval s := by
    unfold Hall.eval
    rw [loc]
  -- The gauge reads only the point below the passed mark.
  have face : HodgeMetric.faceVal Y.B (w.j.lift t) = HodgeMetric.faceVal Y.B (w.j.lift s) :=
    congrArg (fun p => (Y.B.base.pt p).toRingHom)
      (show Y.B.D.loc (w.j.lift t) = Y.B.D.loc (w.j.lift s) from w.j.overlaps loc)
  refine ⟨t, max 1 (Y.floor (w.j.lift t)), here, eval, ?_, ?_, le_max_left _ _, ?_⟩
  · rw [bounds.region_eq]
    exact ⟨t, here, rfl⟩
  · change IsUnit (Y.g.map ⇑(HodgeMetric.faceVal Y.B (w.j.lift t)))
    rw [face]
    exact bounds.boundedGauge.unit
  · have := Real.add_one_le_exp (max 1 (Y.floor (w.j.lift t)))
    have := le_max_right 1 (Y.floor (w.j.lift t))
    linarith

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
