import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

/-- The projection from the graph of roots is open for a family of
monic polynomials of fixed degree, even when their roots collide. -/
theorem open_roots {B : Type} [TopologicalSpace B] {d : ℕ}
    (P : B → Polynomial ℂ) (deg : ∀ b, (P b).natDegree = d)
    (monic : ∀ b, (P b).Monic) (h : ∀ z, Continuous (fun b => (P b).eval z)) :
    IsOpenMap (fun u : {u : B × ℂ // (P u.1).IsRoot u.2} => u.val.1) := by
  refine IsOpenMap.of_nhds_le fun ⟨⟨b, z⟩, hz⟩ t ht => ?_
  rw [Filter.mem_map, nhds_subtype_eq_comap, Filter.mem_comap, nhds_prod_eq] at ht
  obtain ⟨s, hs, hst⟩ := ht
  obtain ⟨t₁, ht₁, t₂, ht₂, hprod⟩ := Filter.mem_prod_iff.mp hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht₂
  have hz' : (P b).eval z = 0 := hz
  have hlt : ∀ᶠ b' in nhds b, ‖(P b').eval z‖ < ε ^ d :=
    ((h z).tendsto b).norm.eventually (gt_mem_nhds (by simpa [hz'] using pow_pos hε d))
  filter_upwards [ht₁, hlt] with b' hb' hlt'
  obtain ⟨r, hr, hrz⟩ : ∃ r ∈ (P b').roots, ‖z - r‖ < ε := by
    by_contra! H
    have hsplit := IsAlgClosed.splits (P b')
    rw [hsplit.eval_eq_prod_roots_of_monic (monic b'), ← deg b', hsplit.natDegree_eq_card_roots,
      ← normHom_apply, map_multiset_prod, Multiset.map_map] at hlt'
    have key := Multiset.prod_map_le_prod_map₀ (fun _ => ε) (normHom ∘ (z - ·))
      (fun _ _ => hε.le) H
    rw [Multiset.map_const', Multiset.prod_replicate] at key
    exact (key.trans_lt hlt').false
  have hroot : (P b').IsRoot r := (Polynomial.mem_roots (monic b').ne_zero).mp hr
  exact @hst ⟨(b', r), hroot⟩ (hprod (Set.mk_mem_prod hb'
    (hball (Metric.mem_ball.mpr (by rwa [dist_comm, dist_eq_norm])))))

end SectionConjecture.LogBound.PlaneAnchor.Comb
