import SectionConjecture.LogBound.SeedEstimates.LeafMatrices
import SectionConjecture.LogBound.SeedEstimates.ReferenceBounds

/-!
# A uniform window for a detector on its gauge open

Trmark 122–149. A compact set of marked points supplies a single ready
depth, including the norm bound for the direction with varying slope.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory GenericArcs Pivot
open scoped Classical

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H} {d : ℕ}

/-- On the gauge open the lifted detector frame is invertible at every mark. -/
theorem frame_unit_at (unit : IsUnit (f.ψ (denominator w))) (s : H.Mark) :
    IsUnit (Y.frame ((w.j.comp f).lift s)) := by
  have h := (restricted_frame unit).map (RingHom.mapMatrix (H.eval s))
  change IsUnit (((sheet Y.g).map (w.j.comp f).ψ).map (H.eval s)) at h
  rw [(w.j.comp f).eval_matrix] at h
  exact h

/-- One bound works for all points in the chosen compact subchart and all
their evaluations of the given algebraic slope. -/
theorem uniform_window (good : Y.Good d) (unit : IsUnit (f.ψ (denominator w)))
    (a : Y.ι) (c : H.A) (W : Set H.Mark) (hW : IsCompact W)
    (hs : ∀ s ∈ W, (w.j.comp f).lift s ∈ Y.S) :
    ∃ u : ℝ, 1 ≤ u ∧ (∀ s ∈ W, Y.Ready ((w.j.comp f).lift s) u) ∧
      ∀ s ∈ W, ‖(Pi.single a (H.eval s c) : Y.ι → ℂ)‖ ≤ Real.exp u := by
  let y := (w.j.comp f).lift
  have hu : ∀ z ∈ y '' W, IsUnit (Y.frame z) := by
    rintro _ ⟨s, _, rfl⟩
    exact frame_unit_at unit s
  have hc : Continuous (fun s => H.eval s c) :=
    (Sol.continuous_apply c).comp H.loc.continuous
  obtain ⟨B, hB⟩ := hW.bddAbove_image hc.norm.continuousOn
  obtain ⟨b, hb⟩ := (hW.image y.continuous).bddAbove_image
    (continuousOn_floor Y good _ hu)
  let u := max 1 (max b B)
  have he : u ≤ Real.exp u :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
  refine ⟨u, le_max_left _ _, fun s h => ?_, fun s h => ?_⟩
  · have hy : y s ∈ y '' W := Set.mem_image_of_mem _ h
    refine ⟨hs s h, hu _ hy, le_max_left _ _, ?_⟩
    exact (hb ⟨y s, hy, rfl⟩).trans ((le_max_of_le_right (le_max_left _ _)).trans he)
  · rw [Pi.norm_single]
    exact (hB ⟨s, h, rfl⟩).trans ((le_max_of_le_right (le_max_right _ _)).trans he)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
