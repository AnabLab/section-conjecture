import SectionConjecture.LogBound.SpecializedProjection.Distance

/-!
# Simultaneous estimates on all branches

In Proposition 12.1 (`prop:two`) the sample varies and its branches
have no fixed indexing set. Work uniformly over every evaluation with
the asserted input distance, keeping exponential decay even after
specializing regular functions.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations

noncomputable section

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}

namespace Original.Charts.Multiple.Ring

variable (D : s.Ring c)

theorem tendsto_local :
    Tendsto (fun g : D.S →ₐ[k] ℂ_[p] => (g : D.S → ℂ_[p])) D.approaching
      (𝓝 (D.localPoint : D.S → ℂ_[p])) := by
  apply tendsto_pi_nhds.mpr
  intro r
  obtain ⟨K, _, hK⟩ := D.bound r
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hK ?_
  simpa only [mul_zero] using D.gap_zero.const_mul K

theorem uniform {P : (D.S →ₐ[k] ℂ_[p]) → Prop} (h : ∀ᶠ g in D.approaching, P g)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ g, D.gap g ≤ t i → P g := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp (eventually_comap.mp h)
  filter_upwards [ht.eventually_lt_const hδ] with i hi
  intro g hg
  have h0 : 0 ≤ D.gap g := dist_nonneg
  have hm : D.gap g ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact hg.trans_lt hi
  exact h hm g rfl

/-- Prescribed neighborhoods, even for a growing number of evaluations. -/
theorem inside {W : Set (D.S → ℂ_[p])} (hW : W ∈ 𝓝 (D.localPoint : D.S → ℂ_[p]))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ g, D.gap g ≤ t i → (g : D.S → ℂ_[p]) ∈ W :=
  D.uniform (D.tendsto_local.eventually hW) ht

/-- Every fixed finite family retains exponential proximity. -/
theorem precise (w : Finset D.S) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∀ᶠ i in atTop, ∀ g, D.gap g ≤ Real.exp (-t i) →
      AV.Local.Near w D.localPoint g (Real.exp (-t i / 2)) := by
  suffices ∀ᶠ i in atTop, ∀ r ∈ w, ∀ g, D.gap g ≤ Real.exp (-t i) →
      ‖g r - D.localPoint r‖ ≤ Real.exp (-t i / 2) by
    filter_upwards [this] with i hi
    exact fun g hg r hr => hi r hr g hg
  apply (eventually_all_finset w).mpr
  intro r _
  obtain ⟨K, _, hk⟩ := D.bound r
  have hx : Tendsto (fun i => Real.exp (-t i)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hy := Real.tendsto_exp_atTop.comp (ht.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [D.uniform hk hx, hy.eventually_ge_atTop K] with i hi hi'
  intro g hg
  refine (hi g hg).trans ((mul_le_mul hi' hg dist_nonneg (Real.exp_pos _).le).trans ?_)
  change Real.exp (t i / 2) * Real.exp (-t i) ≤ _
  rw [← Real.exp_add, show t i / 2 + -t i = -t i / 2 by ring]

end Original.Charts.Multiple.Ring

end

end SectionConjecture.LogBound.Counterexample
