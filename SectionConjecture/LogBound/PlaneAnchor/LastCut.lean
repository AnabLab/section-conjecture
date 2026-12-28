import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The last exit of two arcs through a common coordinate boundary

For the single nodal turn in Prefix III. Near the initial point, two arcs
have the same radius in a chart. A sufficiently small sphere cuts both
arcs at the same last time, with the remainder of each arc outside the ball.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology
open scoped unitInterval

/-- Only the initial segment is required to lie in the chart. The set
`good` keeps any further local information needed at the cutting time. -/
theorem last_cut {X : Type} [TopologicalSpace X] [T2Space X] {x : X}
    (e : OpenPartialHomeomorph X (ℂ × ℂ)) (hx : x ∈ e.source) (hz : e x = 0)
    (p q : C(I, X)) (hp : p 0 = x) (hq : q 0 = x)
    (away : ∀ t : I, 0 < t → p t ≠ x ∧ q t ≠ x)
    (good : Set I) (near : ∀ᶠ t in 𝓝 (0 : I),
      t ∈ good ∧ p t ∈ e.source ∧ q t ∈ e.source ∧ ‖e (p t)‖ = ‖e (q t)‖) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ t ∈ good,
      p t ∈ e.source ∧ q t ∈ e.source ∧ ‖e (p t)‖ = r ∧ ‖e (q t)‖ = r ∧
      ∀ s : I, t ≤ s → (p s ∈ e.source → r ≤ ‖e (p s)‖) ∧
        (q s ∈ e.source → r ≤ ‖e (q s)‖) := by
  -- an open neighbourhood `O` of `0` on which `near` holds, away from `1`
  have h01 : (0 : I) < 1 := zero_lt_one
  obtain ⟨O, hOsub, hOopen, h0O⟩ := mem_nhds_iff.mp (near.and (eventually_lt_nhds h01))
  -- the images of the complement are compact and miss `x`
  set A : Set X := p '' Oᶜ ∪ q '' Oᶜ with hAdef
  have hAc : IsCompact A :=
    (hOopen.isClosed_compl.isCompact.image p.continuous).union
      (hOopen.isClosed_compl.isCompact.image q.continuous)
  have hpos (t : I) (ht : t ∈ Oᶜ) : 0 < t :=
    lt_of_le_of_ne unitInterval.nonneg' fun h => ht (by rw [← h]; exact h0O)
  have hxA : x ∉ A := by
    rintro (⟨t, ht, hpt⟩ | ⟨t, ht, hqt⟩)
    · exact (away t (hpos t ht)).1 hpt
    · exact (away t (hpos t ht)).2 hqt
  -- a closed ball about `0` in the target, taken by `e.symm` outside `A`
  have h0t : (0 : ℂ × ℂ) ∈ e.target := hz ▸ e.map_source hx
  have hsymm0 : e.symm 0 = x := by
    rw [← hz]
    exact e.left_inv hx
  have hW : e.target ∩ e.symm ⁻¹' Aᶜ ∈ 𝓝 (0 : ℂ × ℂ) := by
    refine Filter.inter_mem (e.open_target.mem_nhds h0t) ?_
    apply (e.continuousAt_symm h0t).preimage_mem_nhds
    rw [hsymm0]
    exact hAc.isClosed.isOpen_compl.mem_nhds hxA
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  -- the points of the source with coordinate norm at most `r`
  set K : Set X := e.symm '' Metric.closedBall (0 : ℂ × ℂ) r with hKdef
  have hsub : Metric.closedBall (0 : ℂ × ℂ) r ⊆ e.target ∩ e.symm ⁻¹' Aᶜ :=
    (Metric.closedBall_subset_closedBall hr.2.le).trans hball
  have hK (y : X) : y ∈ K ↔ y ∈ e.source ∧ ‖e y‖ ≤ r := by
    constructor
    · rintro ⟨z, hzb, rfl⟩
      refine ⟨e.map_target (hsub hzb).1, ?_⟩
      rw [e.right_inv (hsub hzb).1]
      exact mem_closedBall_zero_iff.mp hzb
    · rintro ⟨hy, hyr⟩
      exact ⟨e y, mem_closedBall_zero_iff.mpr hyr, e.left_inv hy⟩
  have hKA : K ⊆ Aᶜ := by
    rintro _ ⟨z, hzb, rfl⟩
    exact (hsub hzb).2
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hsub hz).1)).isClosed
  -- the last time at which one of the paths lies in `K`
  set T : Set I := p ⁻¹' K ∪ q ⁻¹' K with hTdef
  have hTc : IsClosed T := (hKc.preimage p.continuous).union (hKc.preimage q.continuous)
  have h0T : (0 : I) ∈ T := by
    refine Or.inl ((hK _).mpr ⟨hp ▸ hx, ?_⟩)
    rw [hp, hz, norm_zero]
    exact hr.1.le
  obtain ⟨t, htT, htmax⟩ := hTc.isCompact.exists_isGreatest ⟨0, h0T⟩
  have hnotK (s : I) (hs : t < s) : p s ∉ K ∧ q s ∉ K :=
    ⟨fun h => not_le.mpr hs (htmax (Or.inl h)), fun h => not_le.mpr hs (htmax (Or.inr h))⟩
  -- that time lies in `O`
  have htO : t ∈ O := by
    by_contra htO
    rcases htT with h | h
    · exact hKA h (Or.inl ⟨t, htO, rfl⟩)
    · exact hKA h (Or.inr ⟨t, htO, rfl⟩)
  obtain ⟨⟨hgood, hps, hqs, heq⟩, ht1⟩ := hOsub htO
  have hle : ‖e (p t)‖ ≤ r := by
    rcases htT with h | h
    · exact ((hK _).mp h).2
    · rw [heq]
      exact ((hK _).mp h).2
  -- a strict inequality at `t` would persist to a later time in `T`
  have hpr : ‖e (p t)‖ = r := by
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hV : p ⁻¹' (e.source ∩ e ⁻¹' Metric.ball 0 r) ∈ 𝓝 t :=
      ((e.isOpen_inter_preimage Metric.isOpen_ball).preimage p.continuous).mem_nhds
        ⟨hps, mem_ball_zero_iff.mpr hlt⟩
    obtain ⟨u, hu, hIoo⟩ :=
      (mem_nhdsGT_iff_exists_Ioo_subset' ht1).mp (mem_nhdsWithin_of_mem_nhds hV)
    obtain ⟨s, hts, hsu⟩ := exists_between (Set.mem_Ioi.mp hu)
    obtain ⟨hs1, hs2⟩ := hIoo ⟨hts, hsu⟩
    exact (hnotK s hts).1 ((hK _).mpr ⟨hs1, (mem_ball_zero_iff.mp hs2).le⟩)
  have hqr : ‖e (q t)‖ = r := heq.symm.trans hpr
  refine ⟨t, hgood, hps, hqs, hpr, hqr, fun s hts => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rcases hts.lt_or_eq with hlt | rfl
    · exact (not_le.mp fun h => (hnotK s hlt).1 ((hK _).mpr ⟨hs, h⟩)).le
    · exact hpr.ge
  · rcases hts.lt_or_eq with hlt | rfl
    · exact (not_le.mp fun h => (hnotK s hlt).2 ((hK _).mpr ⟨hs, h⟩)).le
    · exact hqr.ge

end SectionConjecture.LogBound.PlaneAnchor.Fermat
