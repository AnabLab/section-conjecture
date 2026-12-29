import SectionConjecture.LogBound.PlaneAnchor.SheetMark

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Filter Topology
open scoped unitInterval

/-- C2.12–15 of #2721, trperiod, Lemma `lem:gen`. Choose a positive
cut before lifting the logarithmic window. Prescribing the lift at
that one cut fixes the marked ray and the end of each positive turn. -/
theorem reference_sheet (H : Hall) {X : Type} (coord : H.Pt → X)
    (inj : Function.Injective coord) (axis : ℂ → X)
    (z : I → ℂ) (mark : I → H.Mark)
    (hz : ContinuousOn z (Set.Ioi 0)) (hm : ContinuousOn mark (Set.Ioi 0))
    (lim : Tendsto (fun i => Puiseux.q (z i)) (𝓝[>] 0) (𝓝 0))
    (base : ∀ i, 0 < i → coord (H.loc (mark i)) = axis (Puiseux.q (z i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : I), ‖Puiseux.q (z t)‖ < ε ∧
      ∀ s : ℂ → H.Mark, ContinuousOn s {v | ‖Puiseux.q v‖ < ε} →
        (∀ v, ‖Puiseux.q v‖ < ε → coord (H.loc (s v)) = axis (Puiseux.q v)) →
        s (z t) = mark t →
        ∀ i : I, 0 < i → i ≤ t → s (z i) = mark i ∧
          ∀ u (γ : Path (mark i) u),
            (∀ j : I, coord (H.loc (γ j)) = axis (Puiseux.q (z i + (j : ℂ)))) →
              s (z i + 1) = u := by
  have hdist (j : I) : dist j 0 = (j : ℝ) := by
    rw [Subtype.dist_eq, Set.Icc.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg j.2.1]
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (lim (Metric.ball_mem_nhds 0 hε))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : I) hδ)]
    with t ht0 htδ
  have hU (j : I) (hj : 0 < j) (hjt : j ≤ t) : ‖Puiseux.q (z j)‖ < ε := by
    have hjδ : j ∈ Metric.ball (0 : I) δ := by
      rw [Metric.mem_ball, hdist] at htδ ⊢
      exact lt_of_le_of_lt (Subtype.coe_le_coe.2 hjt) htδ
    simpa [mem_ball_zero_iff] using hsub ⟨hjδ, hj⟩
  refine ⟨hU t ht0 le_rfl, fun s hs hsa hst i hi hit => ?_⟩
  have hi' : (0 : ℝ) < i := Subtype.coe_lt_coe.2 hi
  have hit' : (i : ℝ) ≤ t := Subtype.coe_le_coe.2 hit
  let c : I → I := fun r => ⟨(1 - r) * t + r * i, by
    have h1 := r.2.1; have h2 := r.2.2; have h3 := t.2.2
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hit'),
      mul_nonneg h1 (sub_nonneg.2 hit')]⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have hci (r : I) : i ≤ c r := by
    have h2 := r.2.2
    change (i : ℝ) ≤ (1 - r) * t + r * i
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hit')]
  have hct (r : I) : c r ≤ t := by
    have h1 := r.2.1
    change (1 - r) * t + r * i ≤ (t : ℝ)
    nlinarith [mul_nonneg h1 (sub_nonneg.2 hit')]
  have hcpos (r : I) : 0 < c r := lt_of_lt_of_le hi (hci r)
  have hzc : Continuous fun r => z (c r) := hz.comp_continuous hc fun r => hcpos r
  have hsc : Continuous fun r => s (z (c r)) :=
    hs.comp_continuous hzc fun r => hU _ (hcpos r) (hct r)
  have hmc : Continuous fun r => mark (c r) := hm.comp_continuous hc fun r => hcpos r
  have hc0 : c 0 = t := Subtype.ext (by simp [c])
  have hc1 : c 1 = i := Subtype.ext (by simp [c])
  have heq := H.covering.eq_of_comp_eq hsc hmc
    (funext fun r => inj ((hsa _ (hU _ (hcpos r) (hct r))).trans (base _ (hcpos r)).symm))
    0 (by simp only [hc0, hst])
  have h1 : s (z i) = mark i := by simpa [hc1] using congrFun heq 1
  refine ⟨h1, fun u γ hγ => ?_⟩
  have hmem (j : I) : ‖Puiseux.q (z i + (j : ℂ))‖ < ε := by
    have := hU i hi hit
    rw [Puiseux.norm_q] at this ⊢
    simpa using this
  have hsj : Continuous fun j : I => s (z i + (j : ℂ)) :=
    hs.comp_continuous (by fun_prop) hmem
  have heq' := H.covering.eq_of_comp_eq hsj γ.continuous
    (funext fun j => inj ((hsa _ (hmem j)).trans (hγ j).symm)) 0 (by simp [h1])
  simpa using congrFun heq' 1

end SectionConjecture.LogBound.PlaneAnchor.Transport
