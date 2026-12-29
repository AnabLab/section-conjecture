import SectionConjecture.LogBound.SeedEstimates.ReferenceMargins

/-!
# One clearance and size bound along the moving reference vertices
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.NumberTheory.Transcendence PeriodBounds MarkedCharts Filter Topology

/-- Use an entire finite collection of reference walks. The same radius
and size bound hold near every base, before the two ends are displaced
from the cusp. Repeated vertices may occur at nonadjacent indices. -/
theorem stop_clearance {I : Type} [Finite I]
    {T : I → Type} [∀ i, TopologicalSpace (T i)] {S : I → Bottom} {n : I → ℕ}
    (x : ∀ i, T i) (a : ∀ i, T i → (S i).A →+* ℂ)
    (z : ∀ i, T i → Fin (n i + 1) → ℂ)
    (cont : ∀ i h, ContinuousAt (fun t => a i t h) (x i))
    (vertex : ∀ i j, ContinuousAt (fun t => z i t j) (x i))
    (cusp : ∀ i, (S i).c ∈ (S i).C.holes)
    (avoids : ∀ i j, ∀ h ∈ (S i).C.holes, z i (x i) j ≠ a i (x i) h)
    (step : ∀ i (j : Fin (n i)), z i (x i) j.castSucc ≠ z i (x i) j.succ) :
    ∃ (D r : ℝ), 0 ≤ D ∧ 0 < r ∧ ∀ i, ∀ᶠ t in 𝓝 (x i),
      ‖a i t (S i).c‖ + 1 ≤ D ∧
      (∀ j, ‖z i t j‖ ≤ D ∧ r ≤ dist (z i t j) (a i t (S i).c) ∧
        ∀ h ∈ (S i).C.holes, r ≤ dist (z i t j) (a i t h)) ∧
      ∀ j : Fin (n i), r ≤ dist (z i t j.castSucc) (z i t j.succ) := by
  -- A strict upper bound at the base persists nearby, for all large `D`.
  have upper {i : I} {f : T i → ℝ} (hf : ContinuousAt f (x i)) :
      ∀ᶠ D : ℝ in atTop, ∀ᶠ t in 𝓝 (x i), f t ≤ D := by
    filter_upwards [eventually_gt_atTop (f (x i))] with D hD
    exact hf.eventually (ge_mem_nhds hD)
  -- Two distinct points at the base stay `r` apart nearby, for all small `r`.
  have apart {i : I} {f g : T i → ℂ} (hf : ContinuousAt f (x i))
      (hg : ContinuousAt g (x i)) (ne : f (x i) ≠ g (x i)) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t in 𝓝 (x i), r ≤ dist (f t) (g t) := by
    filter_upwards [(eventually_lt_nhds (dist_pos.mpr ne)).filter_mono nhdsWithin_le_nhds]
      with r hr
    exact (hf.dist hg).eventually (le_mem_nhds hr)
  have sizes : ∀ᶠ D : ℝ in atTop, ∀ i, ∀ᶠ t in 𝓝 (x i),
      ‖a i t (S i).c‖ + 1 ≤ D ∧ ∀ j, ‖z i t j‖ ≤ D := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [upper ((cont i (S i).c).norm.add continuousAt_const),
      eventually_all.mpr fun j => upper (vertex i j).norm] with D h₀ h₁
    exact h₀.and (eventually_all.mpr h₁)
  have gaps : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, ∀ᶠ t in 𝓝 (x i),
      (∀ j, ∀ h ∈ (S i).C.holes, r ≤ dist (z i t j) (a i t h)) ∧
      ∀ j : Fin (n i), r ≤ dist (z i t j.castSucc) (z i t j.succ) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_all.mpr fun j => (eventually_all_finset (S i).C.holes).mpr
        fun h hh => apart (vertex i j) (cont i h) (avoids i j h hh),
      eventually_all.mpr fun j => apart (vertex i _) (vertex i _) (step i j)] with r h₀ h₁
    exact (eventually_all.mpr fun j => (eventually_all_finset _).mpr (h₀ j)).and
      (eventually_all.mpr h₁)
  obtain ⟨D, hD, nonneg⟩ := (sizes.and (eventually_ge_atTop 0)).exists
  obtain ⟨r, hr, pos⟩ := (gaps.and self_mem_nhdsWithin).exists
  refine ⟨D, r, nonneg, pos, fun i => ?_⟩
  filter_upwards [hD i, hr i] with t ⟨h₀, h₁⟩ ⟨h₂, h₃⟩
  exact ⟨h₀, fun j => ⟨h₁ j, h₂ j _ (cusp i), h₂ j⟩, h₃⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
