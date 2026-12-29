import Mathlib.Topology.Algebra.ClopenNhdofOne

set_option autoImplicit false

namespace SectionConjecture.Standard

/-- The subgroup step in the construction of a sturdy cover.
An ambient normal subgroup which is open inside the geometric
subgroup is the trace of an open normal subgroup of the full group. -/
theorem exists_openNormalSubgroup_inf_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (H K : Subgroup G) [K.Normal] (hle : K ≤ H)
    (hop : IsOpen (H.subtype ⁻¹' (K : Set G))) :
    ∃ N : OpenNormalSubgroup G, N.toSubgroup ⊓ H = K := by
  obtain ⟨U, hU, hUK⟩ := isOpen_induced_iff.mp hop
  have h1 : (1 : G) ∈ U := by
    have h : (1 : H) ∈ Subtype.val ⁻¹' U := by
      rw [hUK]
      exact K.one_mem
    exact h
  obtain ⟨N₀, hNU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  have hNK : N₀.toSubgroup ⊓ H ≤ K := by
    rintro g ⟨hgN, hgH⟩
    have hg : (⟨g, hgH⟩ : H) ∈ Subtype.val ⁻¹' U := hNU hgN
    rw [hUK] at hg
    exact hg
  have := N₀.isNormal'
  let N : OpenNormalSubgroup G :=
    { toSubgroup := N₀.toSubgroup ⊔ K
      isOpen' := Subgroup.isOpen_mono le_sup_left N₀.isOpen'
      isNormal' := Subgroup.sup_normal _ _ }
  refine ⟨N, le_antisymm ?_ (le_inf le_sup_right hle)⟩
  rintro x ⟨hxN, hxH⟩
  have hx : x ∈ ((N₀.toSubgroup ⊔ K : Subgroup G) : Set G) := hxN
  rw [Subgroup.normal_mul] at hx
  obtain ⟨n, hn, k, hk, rfl⟩ := hx
  have hnH : n ∈ H := by
    have h := H.mul_mem hxH (H.inv_mem (hle hk))
    rwa [mul_inv_cancel_right] at h
  exact K.mul_mem (hNK ⟨hn, hnH⟩) hk

end SectionConjecture.Standard
