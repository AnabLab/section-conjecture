import SectionConjecture.LogBound.SeedCategory.DetectorSharp
import OAI.AlgebraicGeometry.ZilberPink.Period.Retract
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Growth

/-!
# Low jumps on a fixed compact set

Trmark 95–111. The compact set is an ordinary set of target marks
chosen before the scale. Its role here concerns the reference picks.
No compactness of arbitrary jumps is asserted.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory Nonstandard FlagRealization

theorem compact_low (X : SystemData) (T : Set X.X.H.Mark) (hc : IsCompact T) :
    ∀ᵂ M, ∀ {S : Transport.Scale}, S.Good → ∀ v : Jump ☆X, ☆(v.y ∈ T) → LowJump ☆X S.k v := by
  have cont : Continuous (fun y => Real.log (2 + ‖X.X.place y‖)) :=
    (continuous_const.add X.X.continuous_place.norm).log (fun y =>
      (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 2) (norm_nonneg (X.X.place y))).ne')
  obtain ⟨B,hB⟩ := hc.bddAbove_image cont.continuousOn
  have ht (y) (hy : y ∈ T) : Real.log (2 + ‖X.X.place y‖) ≤ B := hB ⟨y,hy,rfl⟩
  eventually M =>
  intro S h v hv
  unfold LowJump
  refine ((‡(limited_fixed B)).subpower h.k).of_le ?_
  transfer [hv]
  exact ht _ hv

variable [Tangent.Current]

theorem returns_on (X : SystemData) (T : Set X.X.H.Mark) (hc : IsCompact T) :
    ∀ᵂ M, ∀ {n : Ix} {Y : EstimateFamily n} {w : InternalDetector ☆X Y}
      {m d s}, w.SatisfiesBounds m d s →
      ∀ {S : Transport.Scale}, S.Good → ∀ v : Jump ☆X, ☆(v.y ∈ T) →
      Y.ReturnEstimates S (Y.landing (w.give v)) := by
  eventually M =>
  intro n Y w m d s h S hg v hv
  exact ‡InternalDetector.low h hg v (‡(compact_low X T hc) hg v hv)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
