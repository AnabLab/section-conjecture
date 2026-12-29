import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UnitInterval

/-!
# Variation of analytic units on short rays

This file proves the uniform ray estimate of C2.16, point 4 of the finite comparison
on the radial probe for issue #2721 (work item #3438). A local Lipschitz bound and
nonvanishing at the central point give a common lower norm bound on short rays.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology
open scoped unitInterval

/-- On every sufficiently short closed ray, uniformly near the chosen
parameter, the angular unit varies slowly compared to its minimum norm. -/
theorem ray_unit_bound {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p : B} {H : B × ℂ → ℂ} (ha : AnalyticAt ℂ H (p, 0)) (hu : H (p, 0) ≠ 0) :
    ∀ᶠ y : B × ℂ in 𝓝 (p, 0), ∃ (h : C(I, ℂ)) (K : ℝ), 0 ≤ K ∧
      (∀ t : I, h t = H (y.1, (t : ℂ) * y.2)) ∧
      (∀ t, 2 * K < ‖h t‖) ∧
      ∀ s t : I, ‖h s - h t‖ ≤ K * |(s : ℝ) - (t : ℝ)| := by
  obtain ⟨L, S, hS, hL⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  have hpos : 0 < ‖H (p, 0)‖ := norm_pos_iff.mpr hu
  have hlower : ∀ᶠ z in 𝓝 (p, 0), ‖H (p, 0)‖ / 2 < ‖H z‖ :=
    ha.continuousAt.norm.eventually (eventually_gt_nhds (half_lt_self hpos))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hlower)
  have hsmall : ∀ᶠ y : B × ℂ in 𝓝 (p, 0),
      2 * ((L : ℝ) * ‖y.2‖) < ‖H (p, 0)‖ / 2 := by
    have hc : Continuous (fun y : B × ℂ ↦ 2 * ((L : ℝ) * ‖y.2‖)) :=
      continuous_const.mul (continuous_const.mul continuous_snd.norm)
    exact hc.continuousAt.eventually (eventually_lt_nhds (by simpa using half_pos hpos))
  filter_upwards [Metric.ball_mem_nhds (p, 0) hr, hsmall] with y hy hsmall
  have hmem (t : I) : (y.1, (t : ℂ) * y.2) ∈ S ∧
      ‖H (p, 0)‖ / 2 < ‖H (y.1, (t : ℂ) * y.2)‖ := by
    apply hball
    change dist (y.1, (t : ℂ) * y.2) (p, 0) < r
    refine lt_of_le_of_lt ?_ hy
    rw [Prod.dist_eq, Prod.dist_eq]
    apply max_le_max le_rfl
    simp only [dist_zero_right, norm_mul]
    have ht : ‖(t : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1] using t.2.2
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have hdist (s t : I) :
      dist (y.1, (s : ℂ) * y.2) (y.1, (t : ℂ) * y.2) = ‖y.2‖ * dist s t := by
    rw [dist_prod_same_left, dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    rw [Subtype.dist_eq, Real.dist_eq, mul_comm]
  have hlip : LipschitzWith (L * ‖y.2‖₊) (fun t : I ↦ H (y.1, (t : ℂ) * y.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    calc
      dist (H (y.1, (s : ℂ) * y.2)) (H (y.1, (t : ℂ) * y.2)) ≤
          (L : ℝ) * dist (y.1, (s : ℂ) * y.2) (y.1, (t : ℂ) * y.2) :=
        hL.dist_le_mul _ (hmem s).1 _ (hmem t).1
      _ = ((L * ‖y.2‖₊ : NNReal) : ℝ) * dist s t := by
        rw [hdist, NNReal.coe_mul, coe_nnnorm, mul_assoc]
  refine ⟨⟨_, hlip.continuous⟩, (L : ℝ) * ‖y.2‖,
    mul_nonneg L.coe_nonneg (norm_nonneg _), fun _ ↦ rfl, ?_, ?_⟩
  · intro t
    exact hsmall.trans (hmem t).2
  · intro s t
    simpa only [ContinuousMap.coe_mk, NNReal.coe_mul, coe_nnnorm, dist_eq_norm,
      Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs] using hlip.dist_le_mul s t

end SectionConjecture.LogBound.PlaneAnchor.Node
