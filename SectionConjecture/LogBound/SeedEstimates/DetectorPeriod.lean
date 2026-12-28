import SectionConjecture.LogBound.SeedEstimates.DetectorPeel
import SectionConjecture.LogBound.SeedEstimates.DetectorWindow
import SectionConjecture.LogBound.SeedEstimates.HorizontalLeg

/-!
# The period at the recovered detector

For M3 the root of the recovery plan uses the detector period at the lifted
mark. A single ready depth bounds both changes of basis over the whole window.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H} {d : ℕ}

/-- The period bound for the root of `Ray.plan` is independent of the ray and
the unit inclusion. Compactness is needed only for the set of marked endpoints. -/
theorem shot_bounds [HodgeMetric.Rules] (h : Y.Good d)
    (unit : IsUnit (f.ψ (denominator w))) (V : Set (EmbeddingReturn H))
    (hc : IsCompact ((fun p : EmbeddingReturn H => p.y) '' V))
    (hs : ∀ p ∈ V, (w.j.comp f).lift p.y ∈ Y.S) :
    ∃ C : ℝ, ∀ p ∈ V, ∀ i j,
      ‖(shot w f p).P.val i j‖ ≤ C ∧ ‖(shot w f p).P⁻¹.val i j‖ ≤ C := by
  obtain ⟨u, _, hr, _⟩ := uniform_window h unit w.u 0 _ hc (by
    rintro _ ⟨p, hp, rfl⟩
    exact hs p hp)
  refine ⟨Real.exp (Y.K * u), ?_⟩
  intro p hp i j
  have hb : HodgeMetric.both (shot w f p).P ≤ Real.exp (Y.K * u) :=
    centre_cost h (hr p.y ⟨p, hp, rfl⟩)
  exact ⟨(Matrix.norm_entry_le_entrywise_sup_norm (shot w f p).P.val).trans
      ((le_max_left _ _).trans hb),
    (Matrix.norm_entry_le_entrywise_sup_norm (shot w f p).P⁻¹.val).trans
      ((le_max_right _ _).trans hb)⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
