import SectionConjecture.LogBound.SeedEstimates.DiskChange
import SectionConjecture.LogBound.SeedEstimates.ScalarBills

/-!
# Error room on the two ordered lists at issue

Trchoice 348–425. Count page entries, including repeated factors,
before selecting the sample. A fixed bound per scalar format works
for every flag change on the retained pages.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds TorusLevels
open scoped Grid Alphabet

namespace TourFormats

/-- The moving and scalar errors on the exact lists in the two
invoices fit at a single stage. The scalar tolerances may then
decrease, without changing the stage. -/
theorem page_room (v : TourFormats) (s : ScalarFormats) (D : s.Z → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℝ in atTop,
      (∀ z, √(Nat.card ((v.recipe z).shape (v.shape z)).J : ℝ) *
        (4 * Real.exp (-k / 4)) ≤ ε / 32 * √(Real.log k)) ∧
      ∀ z, ∀ δ ≤ D z,
        √(Nat.card (s.page z).J : ℝ) * δ ≤ ε / 16 * √(Real.log k) := by
  apply Filter.Eventually.and
  · refine eventually_all.mpr fun z => ?_
    filter_upwards [eventually_room (show 0 < ε / 32 by positivity)
      (Nat.card ((v.recipe z).shape (v.shape z)).J) 4] with k hk
    have h : Real.exp (-k / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hk.1])
    refine le_trans ?_ hk.2
    exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by norm_num) h).trans (le_abs_self _)) (Real.sqrt_nonneg _))
  · refine eventually_all.mpr fun z => ?_
    filter_upwards [eventually_room (show 0 < ε / 16 by positivity)
      (Nat.card (s.page z).J) (D z)] with k hk δ hδ
    exact (le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left
      (hδ.trans (le_abs_self _)) (Real.sqrt_nonneg _))).trans hk.2

end TourFormats
end
end SectionConjecture.LogBound.SeedEstimates
