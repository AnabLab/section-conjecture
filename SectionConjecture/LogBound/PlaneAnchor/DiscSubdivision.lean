import Mathlib.Topology.UnitInterval

/-!
# A common subdivision for a family of arcs

Choose finitely many chart domains along one arc. Each closed piece stays
in its chosen domain for every nearby arc, with unchanged subdivision times.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Topology Set
open scoped unitInterval

/-- A subdivision subordinate to the given opens, uniform near the reference parameter. -/
theorem disc_subdivision {α Z : Type*} [TopologicalSpace α] [TopologicalSpace Z]
    (i : α) (g : α × I → Z) (h : Continuous g) (W : I → Set Z)
    (hW : ∀ t, IsOpen (W t)) (hg : ∀ t, g (i, t) ∈ W t) :
    ∃ n : ℕ, ∃ (cut : Fin (n + 1) → I) (centre : Fin n → I),
      cut 0 = 0 ∧ cut (Fin.last n) = 1 ∧ Monotone cut ∧
      ∀ᶠ s in 𝓝 i, ∀ j : Fin n, ∀ t ∈ Icc (cut j.castSucc) (cut j.succ),
        g (s, t) ∈ W (centre j) := by
  have hc : Continuous (fun t => g (i, t)) := h.comp (continuous_const.prodMk continuous_id)
  obtain ⟨u, hu, hm, ⟨n, hn⟩, hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun t => (fun r => g (i, r)) ⁻¹' W t)
    (fun t => (hW t).preimage hc) (fun t _ => mem_iUnion.mpr ⟨t, hg t⟩)
  choose v hv using hs
  refine ⟨n, fun j => u j, fun j => v j, hu, hn n le_rfl, fun _ _ e => hm e, ?_⟩
  refine eventually_all.mpr fun j => isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro t ht
  exact (h.tendsto (i, t)).eventually ((hW (v j)).eventually_mem (hv j ht))

end SectionConjecture.LogBound.PlaneAnchor.Arc
