import SectionConjecture.LogBound.TraceCharts.TranslatedPeriod

/-!
# A uniform disk for the common displacement

Trperiod 981–1013 and trmean 316–323. The accepted division points
have lifts in the compact working set. A fixed inner depth cutoff
also gives a compact set of representatives modulo periods. In both
cases the same positive tolerance suffices for all larger outer depths.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV Filter Topology Metric Trace TraceRows PeriodBoxes

variable {g : ℕ} (r : Region g)

/-- The working set and any fixed inner domain have a uniform margin
inside the sufficiently deep trace domains. -/
theorem common_margin (L₀ : ℝ) :
    ∃ L₁ : ℝ, ∃ δ > (0 : ℝ), ∀ L ≥ L₁, ∀ a ∈ r.D ∪ r.domain L₀,
      ∀ u ∈ ball (0 : Space g) δ, a + u ∈ r.domain L := by
  obtain ⟨T, hT, ht⟩ := SectionNorm.cell r.B
  let E := r.D ∪ T ∩ {a | a ∈ r.U ∧ r.b a ≤ L₀}
  have hc : IsCompact E := r.compact.union (hT.inter_right (r.depth.sublevel L₀))
  have hi : E ⊆ r.U := fun _ h => h.elim (fun hx => r.inside hx) fun hx => hx.2.1
  obtain ⟨M, hM⟩ := hc.bddAbove_image (r.depth.continuous.mono hi)
  have hs : E ⊆ r.domain (M + 1) := fun a ha =>
    ⟨hi ha, (hM (Set.mem_image_of_mem r.b ha)).trans_lt (lt_add_one _)⟩
  obtain ⟨δ, hδ, h⟩ := hc.exists_thickening_subset_open (r.open_domain (M + 1)) hs
  refine ⟨M + 1, δ, hδ, fun L hL a ha u hu => ?_⟩
  have h' (x) (hx : x ∈ E) : x + u ∈ r.domain L := by
    have he := h (mem_thickening_iff.mpr ⟨x, hx,
      show dist (x + u) x < δ by simpa using mem_ball_zero_iff.mp hu⟩)
    exact ⟨he.1, he.2.trans_le hL⟩
  rcases ha with ha | ha
  · exact h' a (.inl ha)
  obtain ⟨x, hx, n, rfl⟩ := ht a
  have hxU := (r.depth.invariant n x).mp ha.1
  have he := h' x (.inr ⟨hx, hxU, (r.depth.periodic n x hxU).symm.trans_le ha.2.le⟩)
  rw [add_right_comm]
  exact ⟨(r.depth.invariant n _).mpr he.1, (r.depth.periodic n _ he.1).trans_lt he.2⟩

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} (q : Origin A g)

/-- A single tolerance for every working lift, every phase and all
root orders. Only the radius of the parameter disk uses the orders. -/
theorem common_period_margin (L₀ : ℝ) :
    ∃ L₁ : ℝ, ∃ ε > (0 : ℝ), ∀ e : Fin g → ℕ+, ∃ ρ > (1 : ℝ),
      ∀ L ≥ L₁, ∀ a ∈ r.D ∪ r.domain L₀, ∀ x : Space g, ‖x‖ ≤ ε →
        let p := fun z : ℂ => a + q.κ (fun i => z ^ (e i : ℕ) * x i)
        DifferentiableOn ℂ p (ball 0 ρ) ∧ Set.MapsTo p (ball 0 ρ) (r.domain L) ∧
          p 0 = a ∧ p 1 = a + q.κ x := by
  obtain ⟨L₁, δ, hδ, h⟩ := common_margin r L₀
  obtain ⟨ε, hε, h'⟩ := common_period_disk q (ball_mem_nhds (0 : Space g) hδ)
  refine ⟨L₁, ε, hε, fun e => ?_⟩
  obtain ⟨ρ, hρ, hp⟩ := h' e
  refine ⟨ρ, hρ, fun L hL a ha x hx => ?_⟩
  have he := hp x hx
  simp only [zero_add] at he
  exact ⟨(differentiableOn_const a).add he.1, fun z hz => h L hL a ha _ (he.2.1 hz),
    (congrArg (a + ·) he.2.2.1).trans (add_zero _), congrArg (a + ·) he.2.2.2⟩

end SectionConjecture.LogBound.TraceCharts
