import SectionConjecture.LogBound.TraceRows.Uniform

/-!
# Keeping both endpoints inside the open for the negative row

Lemma 22.4 and addendum Proposition 41, Step 6. One open
neighbourhood of the compact working set accommodates the
perturbations on every circle at all sufficiently large heights.
Its depth bound also accommodates the compact arc endpoints.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceRows.Region

noncomputable section

open Filter Topology Set Trace

variable {g : ℕ} (r : Region g)

/-- The open on which the internal mean is evaluated. -/
def domain (L : ℝ) : Set (Space g) := {x | x ∈ r.U ∧ r.b x < L}

theorem open_domain (L : ℝ) : IsOpen (r.domain L) :=
  r.depth.continuous.isOpen_inter_preimage r.depth.isOpen isOpen_Iio

/-- Both actual readings are on the open, including any dependence
of the arc point on the perturbation. -/
structure ContainsBoth (K L : ℝ) : Prop where
  arc : r.C ⊆ r.domain L
  common : ∀ x ∈ r.D, ∀ θ, x + r.κ (Trace.angle K θ) ∈ r.domain L

/-- The depth threshold and the lower bound on the perturbation
exponent are fixed by the region alone. -/
theorem thresholds : ∃ K₀ L₀ : ℝ, ∀ K ≥ K₀, ∀ L ≥ L₀, r.ContainsBoth K L := by
  obtain ⟨M, hM⟩ := (r.compact.union r.endpoints).bddAbove_image
    (r.depth.continuous.mono (union_subset r.inside r.live))
  have hs : r.D ∪ r.C ⊆ r.domain (M + 1) :=
    fun z hz => ⟨union_subset r.inside r.live hz,
      (hM (mem_image_of_mem r.b hz)).trans_lt (lt_add_one _)⟩
  obtain ⟨δ, hδ, he⟩ := r.compact.exists_thickening_subset_open
    (r.open_domain (M + 1)) (subset_union_left.trans hs)
  obtain ⟨ε, hε, hκ⟩ := Metric.continuousAt_iff.mp r.analytic.continuousAt δ hδ
  obtain ⟨K₀, hK⟩ := eventually_atTop.mp
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hε))
  refine ⟨K₀, M + 1, ?_⟩
  intro K hk L hl
  have hsub : r.domain (M + 1) ⊆ r.domain L := fun z hz => ⟨hz.1, hz.2.trans_le hl⟩
  refine ⟨subset_union_right.trans (hs.trans hsub), fun x hx θ => hsub (he ?_)⟩
  have hn : ‖Trace.angle K θ‖ ≤ Real.exp (-K) := by
    apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
    intro i
    simp [Trace.angle, torusMap, Complex.norm_exp]
  have hm := hκ (show dist (Trace.angle K θ) 0 < ε by
    rw [dist_zero_right]
    exact hn.trans_lt (hK K hk))
  rw [r.center, dist_zero_right] at hm
  exact Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa [dist_eq_norm] using hm⟩

/-- The same start works for all exponents in the catalogue and all
angles. It also gives the trace bound at those same parameters. -/
theorem admitted (B : Scales.Band) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀) :
    ∃ A > 0, ∀ᶠ k : ℝ in atTop, r.Uniform B k C c₀ A ∧
      ∀ a σ, B.admits a σ → r.ContainsBoth (C * k) (c₀ * k ^ σ) := by
  obtain ⟨A, hA, h⟩ := r.uniform B hC hc
  obtain ⟨K₀, L₀, hr⟩ := r.thresholds
  have ht : Tendsto (fun k : ℝ => C * k) atTop atTop := tendsto_id.const_mul_atTop hC
  have hl : Tendsto (fun k : ℝ => c₀ * k ^ ((7 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (7 : ℝ) / 10)).const_mul_atTop hc
  refine ⟨A, hA, ?_⟩
  filter_upwards [h, ht.eventually_ge_atTop K₀, hl.eventually_ge_atTop L₀,
    eventually_ge_atTop (1 : ℝ)] with k hU hk hl h1
  refine ⟨hU, fun a σ ha => hr _ hk _ (hl.trans (mul_le_mul_of_nonneg_left ?_ hc.le))⟩
  exact Real.rpow_le_rpow_of_exponent_le h1 (B.admitted_common ha).floor.le

end
end SectionConjecture.LogBound.TraceRows.Region
