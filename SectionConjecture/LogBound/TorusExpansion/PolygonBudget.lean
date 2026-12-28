import SectionConjecture.LogBound.LocalSplitting.ReceiverLipschitz
import SectionConjecture.LogBound.TraceCharts.ArcTail
import SectionConjecture.LogBound.TorusExpansion.SampleTime
import SectionConjecture.LogBound.TorusLevels.BeltIssue

/-!
# Choosing the two radii before the issued sample

The convergence disc and the neighbourhood of the reference sheet
only require a fixed depth. The time exponent can be sublinear in
the mesh parameter. The much finer error on the second half of the
path uses the linear depths of the correction and perturbation axes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange.RoleSlots

open Filter Topology Scales TraceCharts LocalSplitting Receiver
open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open Real (exp)

private theorem fixed_polygon_radius {I : Type} [Finite I] (Z : Type) [Fintype Z]
    (B : ℝ) {tol : ℝ} (ht : 0 < tol) {rad : I → ℝ} (pos : ∀ i, 0 < rad i) :
    ∃ r : ℝ, 1 ≤ r ∧ chartDepth Z B 1 < r ∧
      2 * inverseRate Z B * exp (-r) < tol ∧
      ∀ i, 2 * inverseRate Z B * exp (-r) < rad i := by
  have lim : Tendsto (fun r : ℝ => 2 * inverseRate Z B * exp (-r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * inverseRate Z B)
  have all : ∀ᶠ r : ℝ in atTop, ∀ i, 2 * inverseRate Z B * exp (-r) < rad i :=
    eventually_all.mpr fun i => lim.eventually (gt_mem_nhds (pos i))
  exact ((eventually_ge_atTop 1).and ((eventually_gt_atTop (chartDepth Z B 1)).and
    ((lim.eventually (gt_mem_nhds ht)).and all))).exists

set_option maxHeartbeats 400000 in
/-- Use `M + 2` as the coefficient of the arc error in the inverse
arguments. The loss from the Taylor inverse fits in one extra mesh
unit. The result still pays the pitch of the actual belt. -/
theorem eventually_polygon_budget {I : Type} [Finite I] (Z : Type) [Fintype Z]
    (B rate : ℝ) (band : Band) {charge M tol radius : ℝ} (hc : 0 < charge)
    (hM : 0 ≤ M) (ht : 0 < tol) (hr : 0 < radius)
    {rad : I → ℝ} (pos : ∀ i, 0 < rad i) :
    ∃ r : ℝ, 1 ≤ r ∧ chartDepth Z B 1 < r ∧
      2 * inverseRate Z B * exp (-r) < tol ∧
      (∀ i, 2 * inverseRate Z B * exp (-r) < rad i) ∧
    ∀ᶠ κ : ℝ in atTop, ∀ {a s : ℝ}, band.admits a s →
    ∀ {Δ : Type} {o n l : ℕ} (q : BeltAxes Δ o n l a charge),
      q.dep.Sm.val ≤ M * κ → M + 4 ≤ q.dep.delta.val → M + 4 ≤ q.dep.error.val →
      let weight := q.dep.arc (Δ := Δ) κ s
      let x := q.dep.Sm.val / κ * κ + κ
      r ≤ (M + 2) * κ ∧ arcDepth rate r ≤ weight time ∧
      (∀ j, ((M + 2) + 1) * κ ≤ weight (err j)) ∧
      (∀ j, ((M + 2) + 1) * κ ≤ weight (shared (perturb j))) ∧
      inverseRate Z B * exp (-((M + 2) * κ)) ≤ exp (-x) ∧
      exp (-x) < radius ∧ exp (-x) < tol / 2 := by
  obtain ⟨r, h₁, h₂, h₃, h₄⟩ := fixed_polygon_radius Z B ht pos
  refine ⟨r, h₁, h₂, h₃, h₄, ?_⟩
  have lower : 0 < band.lower := by
    have := band.gamma.1
    unfold Band.lower Band.upper
    positivity
  have grow : Tendsto (fun κ : ℝ => charge * κ ^ band.lower) atTop atTop :=
    (tendsto_rpow_atTop lower).const_mul_atTop hc
  have lim := Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop r,
    eventually_ge_atTop (inverseRate Z B), grow.eventually_ge_atTop (arcDepth rate r),
    lim.eventually (gt_mem_nhds hr), lim.eventually (gt_mem_nhds (half_pos ht))]
    with κ hk large cost room sm tiny
  intro a s adm Δ o n l q cap hδ he weight x
  have hκ := zero_lt_one.trans_le hk
  have eq : x = q.dep.Sm.val + κ := by
    unfold x
    rw [div_mul_cancel₀ _ hκ.ne']
  have paid : exp (-x) ≤ exp (-κ) := by
    rw [eq]
    exact Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left q.dep.Sm.property.le))
  refine ⟨large.trans (le_mul_of_one_le_left hκ.le (by linarith only [hM])), ?_,
    fun j => ?_, fun j => ?_, ?_, paid.trans_lt sm, paid.trans_lt tiny⟩
  · change _ ≤ q.dep.time.val * κ ^ q.dep.a
    rw [q.time, q.exponent]
    exact room.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hk adm.1.1) hc.le)
  · exact mul_le_mul_of_nonneg_right
      (show (M + 2) + 1 ≤ q.dep.error.val by linarith only [he]) hκ.le
  · exact mul_le_mul_of_nonneg_right
      (show (M + 2) + 1 ≤ q.dep.delta.val by linarith only [hδ]) hκ.le
  · have hc' : inverseRate Z B ≤ exp κ :=
      cost.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp κ))
    refine (mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, eq, add_mul]
    linarith only [cap]

end SectionConjecture.LogBound.PriceChange.RoleSlots
