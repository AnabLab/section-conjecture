import SectionConjecture.LogBound.LocalSeries.OnDisk

/-!
# Summing the terms of a formal composition

Trperiod 779–855. Each output multi-index receives contributions
from a finite set. A common bound tending to zero with this index
gives unconditional summability of all the pairs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

open Filter Topology

variable {I J K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem summable_pairs {u : I × J → K} {b : J → ℝ}
    (hb : Tendsto b cofinite (𝓝 0)) (hu : ∀ p, ‖u p‖ ≤ b p.2)
    (hs : ∀ j, (fun i => u (i, j)).HasFiniteSupport) : Summable u := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : {j | b j < ε}ᶜ.Finite := hb.eventually (gt_mem_nhds hε)
  change {p | dist (u p) 0 < ε}ᶜ.Finite
  refine (h.biUnion fun j _ => (hs j).image (fun i => (i, j))).subset ?_
  rintro ⟨i, j⟩ hij
  have hle : ε ≤ ‖u (i, j)‖ := by simpa using hij
  refine Set.mem_iUnion₂.mpr ⟨j, not_lt.mpr (hle.trans (hu _)), i, ?_, rfl⟩
  exact norm_pos_iff.mp (hε.trans_le hle)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem exchange {u : I × J → K} (hu : Summable u) {v : I → K} {w : J → K}
    (hv : ∀ i, HasSum (fun j => u (i, j)) (v i))
    (hw : ∀ j, HasSum (fun i => u (i, j)) (w j)) {z : K} (h : HasSum v z) : HasSum w z := by
  have he : ∑' p, u p = z := (hu.hasSum.prod_fiberwise hv).unique h
  have h' : HasSum (fun p : J × I => u (p.2, p.1)) z := by
    rw [← he]
    exact (Equiv.prodComm J I).hasSum_iff.mpr hu.hasSum
  exact h'.prod_fiberwise hw

end SectionConjecture.LogBound.LocalSeries
