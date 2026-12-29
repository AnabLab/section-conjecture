import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.AffineHoles
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric Filter

/-- Vary both ends of a closed route by the same displacement. The
radius and every clearance estimate are uniform in the direction. -/
theorem cusp_edges {n : ℕ} (long : 2 ≤ n) (U : TopologicalSpace.Opens ℂ)
    (holes : Finset ℂ) (cut : ∀ x, x ∈ U ↔ x ∉ holes)
    (c : ℂ) (hc : c ∈ holes) (aux : c + 1 ∉ holes)
    (p : Fin (n + 1) → ℂ)
    (inside : ∀ j, j ≠ 0 → j ≠ Fin.last n → p j ∈ U)
    (step : ∀ j : Fin n, j.castSucc ≠ 0 → j.succ ≠ Fin.last n →
      p j.castSucc ≠ p j.succ) {P : ℝ} (hP : 0 < P) :
    ∃ D₀ : ℝ, P ≤ D₀ ∧ ∀ᶠ k : ℝ in atTop,
      let r := Real.exp (-P * k)
      4 * r ≤ 1 ∧
      (∀ x ∈ holes, x = c ∨ 4 * r ≤ ‖x - c‖) ∧
      (∀ x ∈ holes, 4 * r ≤ ‖x - c - 1‖) ∧
      ∀ D ≥ D₀, ∀ q : Fin (n + 1) → ℂ, dist (q 0) c = r →
        q (Fin.last n) = q 0 →
        (∀ j, j ≠ 0 → j ≠ Fin.last n → q j = p j) →
        ∀ j : Fin n, Edges U (q j.castSucc) (q j.succ) D k := by
  have key : ∀ a : ℝ, 0 < a → ∀ᶠ k : ℝ in atTop, 4 * Real.exp (-P * k) ≤ a := by
    intro a ha
    have h : Tendsto (fun k : ℝ => 4 * Real.exp (-P * k)) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hP))).const_mul 4
    exact h.eventually (ge_mem_nhds ha)
  have hsum : 0 ≤ ∑ j, ‖p j‖ := Finset.sum_nonneg fun j _ => norm_nonneg (p j)
  have hnorm : ∀ j, ‖p j‖ ≤ ∑ i, ‖p i‖ := fun j =>
    Finset.single_le_sum (fun i _ => norm_nonneg (p i)) (Finset.mem_univ j)
  refine ⟨P + (‖c‖ + 1) + ∑ j, ‖p j‖, by linarith [norm_nonneg c], ?_⟩
  have E2 : ∀ᶠ k : ℝ in atTop, ∀ x ∈ holes, x ≠ c → 4 * Real.exp (-P * k) ≤ ‖x - c‖ := by
    refine (eventually_all_finset holes).2 fun x _ => eventually_imp_distrib_left.2 fun hx => ?_
    exact key _ (norm_pos_iff.2 (sub_ne_zero.2 hx))
  have E3 : ∀ᶠ k : ℝ in atTop, ∀ x ∈ holes, 4 * Real.exp (-P * k) ≤ ‖x - c - 1‖ := by
    refine (eventually_all_finset holes).2 fun x hx => key _ (norm_pos_iff.2 fun h => aux ?_)
    rwa [← sub_eq_iff_eq_add'.1 (sub_eq_zero.1 h)]
  have E4 : ∀ᶠ k : ℝ in atTop, ∀ j : Fin (n + 1), j ≠ 0 → j ≠ Fin.last n →
      ∀ x ∈ holes, 4 * Real.exp (-P * k) ≤ dist (p j) x := by
    refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h0 =>
      eventually_imp_distrib_left.2 fun hl => (eventually_all_finset holes).2 fun x hx => ?_
    refine key _ (dist_pos.2 fun h => (cut (p j)).1 (inside j h0 hl) ?_)
    rwa [h]
  have E5 : ∀ᶠ k : ℝ in atTop, ∀ j : Fin n, j.castSucc ≠ 0 → j.succ ≠ Fin.last n →
      4 * Real.exp (-P * k) ≤ dist (p j.castSucc) (p j.succ) :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h0 =>
      eventually_imp_distrib_left.2 fun hl => key _ (dist_pos.2 (step j h0 hl))
  filter_upwards [eventually_ge_atTop (0 : ℝ), key 1 one_pos, E2, E3, E4, E5]
    with k h0 h1 h2 h3 h4 h5
  dsimp only
  have hr : 0 < Real.exp (-P * k) := Real.exp_pos _
  refine ⟨h1, fun x hx => (eq_or_ne x c).imp_right (h2 x hx), h3, ?_⟩
  intro D hD q hq0 hql hqp
  have hPD : P ≤ D := by linarith [norm_nonneg c]
  have hcD : ‖c‖ + 1 ≤ D := by linarith [norm_nonneg c]
  have hsD : ∑ j, ‖p j‖ ≤ D := by linarith [norm_nonneg c]
  have small : Real.exp (-D * k) ≤ Real.exp (-P * k) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hPD h0])
  have first : ‖q 0‖ ≤ D ∧ ∀ x ∈ holes, Real.exp (-D * k) ≤ dist x (q 0) := by
    constructor
    · rw [dist_eq_norm] at hq0
      linarith [norm_sub_norm_le (q 0) c]
    · intro x hx
      by_cases hxc : x = c
      · rw [hxc, dist_comm, hq0]
        exact small
      · have hx4 := h2 x hx hxc
        rw [← dist_eq_norm] at hx4
        linarith [dist_triangle x (q 0) c]
  have clear : ∀ i, ‖q i‖ ≤ D ∧ ∀ x ∈ holes, Real.exp (-D * k) ≤ dist x (q i) := by
    intro i
    by_cases hi : i = 0
    · rw [hi]
      exact first
    by_cases hl : i = Fin.last n
    · rw [hl, hql]
      exact first
    rw [hqp i hi hl]
    refine ⟨(hnorm i).trans hsD, fun x hx => ?_⟩
    rw [dist_comm]
    linarith [h4 i hi hl x hx]
  have ball : ∀ i, Metric.ball (q i) (Real.exp (-D * k)) ⊆ (U : Set ℂ) := by
    intro i z hz
    exact (cut z).2 fun hzh => (not_lt.2 ((clear i).2 z hzh)) (Metric.mem_ball.1 hz)
  have far : ∀ i, i ≠ 0 → i ≠ Fin.last n → Real.exp (-D * k) ≤ dist (p i) (q 0) := by
    intro i hi hl
    linarith [h4 i hi hl c hc, dist_triangle (p i) (q 0) c]
  intro j
  refine ⟨(clear _).1, (clear _).1, ball _, ball _, ?_⟩
  by_cases hj : j.castSucc = 0
  · have hl : j.succ ≠ Fin.last n := by
      intro he
      have h₀ : j.val = 0 := congrArg Fin.val hj
      have h₁ : j.val + 1 = n := congrArg Fin.val he
      omega
    rw [hj, hqp _ (Fin.succ_ne_zero _) hl, dist_comm]
    exact far _ (Fin.succ_ne_zero _) hl
  rw [hqp _ hj (Fin.castSucc_ne_last _)]
  by_cases hl : j.succ = Fin.last n
  · rw [hl, hql]
    exact far _ hj (Fin.castSucc_ne_last _)
  rw [hqp _ (Fin.succ_ne_zero _) hl]
  linarith [h5 j hj hl]

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
