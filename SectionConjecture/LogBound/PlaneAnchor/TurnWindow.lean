import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Filter Set Topology
open scoped unitInterval

/-- Shrink around a single base point on the face uniformly over
a whole turn. Keep a connected punctured neighbourhood, so a rational
marking change is constant on the resulting product. -/
theorem turn_window (i : I) (P : (I × I) × I → Prop)
    (h : ∀ r : I, ∀ᶠ v in 𝓝[(univ ×ˢ Ioi 0) ×ˢ univ] ((i, (0 : I)), r), P v) :
    ∃ W : Set (I × I), W ∈ 𝓝[univ ×ˢ Ioi 0] (i, (0 : I)) ∧
      W ⊆ univ ×ˢ Ioi 0 ∧ IsConnected W ∧ ∀ v ∈ W, ∀ r : I, P (v, r) := by
  have h1 : {v | ∀ r : I, P (v, r)} ∈ 𝓝[univ ×ˢ Ioi (0 : I)] (i, (0 : I)) := by
    have := isCompact_univ.mem_prod_nhdsSet_of_forall (s := {v | P v}) fun r _ => by
      have := h r
      rwa [nhdsWithin_prod_eq, nhdsWithin_univ] at this
    rwa [nhdsSet_univ, mem_prod_top] at this
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhdsWithin_prod_iff.mp h1
  rw [nhdsWithin_univ] at hu
  obtain ⟨a, b, hab, hab_nhds, hab_sub⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  obtain ⟨c, hc, hcv⟩ := (nhdsGT_basis_of_exists_gt ⟨1, zero_lt_one⟩).mem_iff.mp hv
  refine ⟨Icc a b ×ˢ Ioo 0 c, ?_, ?_, ?_, ?_⟩
  · exact mem_nhdsWithin_prod_iff.mpr
      ⟨Icc a b, by rwa [nhdsWithin_univ], Ioo 0 c, Ioo_mem_nhdsGT hc, subset_rfl⟩
  · exact prod_mono (subset_univ _) Ioo_subset_Ioi_self
  · exact (isConnected_Icc (hab.1.trans hab.2)).prod (isConnected_Ioo hc)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩ r
    exact huv ⟨hab_sub hx, hcv hy⟩ r

end SectionConjecture.LogBound.PlaneAnchor.Transport
