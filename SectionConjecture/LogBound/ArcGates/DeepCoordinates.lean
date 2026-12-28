import SectionConjecture.LogBound.ArcGates.PrincipalArch

/-!
# Cancelling the undeformed terms of a Puiseux series

For the common point all nonconstant terms gain the full depth.
On the arc the pure time terms need not have that depth. Evaluate
at the same time with the error and displacement coordinates zero
and cancel those terms before using the coefficient sum bound.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.ArcGates

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith PadicSchanuel Real Filter Topology

variable {J K : Type} [Fintype J] [Field K] {e : J → ℕ+}
    {σ : K →+* completedAt none} {g h : J → ℝ}
    {z z₀ : J → completedAt none} {b C : ℝ} {F : Puiseux J K}

private theorem term_change_le (H : Bill e none σ g 0 b F)
    (hz : ∀ j, ‖z j‖ ≤ rad e h j)
    (S : Set J) (off : ∀ j ∉ S, z₀ j = z j) (zero : ∀ j ∈ S, z₀ j = 0)
    (gain : ∀ i ∈ F.support, (∃ j ∈ S, i j ≠ 0) → C + depth e g i ≤ depth e h i)
    (i : J → ℤ) :
    ‖term σ z F i - term σ z₀ F i‖ ≤
      exp (-C) * (‖σ (F.coeff i)‖ * exp (-depth e g (i + 0))) := by
  classical
  rw [add_zero]
  by_cases hc : F.coeff i = 0
  · simp [term, hc]
  have hi := (HahnSeries.mem_support _ _).mpr hc
  by_cases touch : ∃ j ∈ S, i j ≠ 0
  · have large := gain i hi touch
    obtain ⟨j, hj, he⟩ := touch
    have hz₀ : term σ z₀ F i = 0 := by
      rw [term, mon, Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [zero j hj, zero_zpow _ he]), mul_zero]
    have hn : 0 ≤ i := by simpa only [add_zero] using H.support i hi
    rw [hz₀, sub_zero, term, norm_mul, mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left
      ((norm_mon_le e (i := i) hz (fun j hj => (not_lt_of_ge (hn j) hj).elim)).trans
        (exp_le_exp.mpr (by linarith only [large]))) (norm_nonneg _)
  · have same : mon z₀ i = mon z i := by
      unfold mon
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · have eq : i j = 0 := Classical.byContradiction fun h => touch ⟨j, hj, h⟩
        rw [eq, zpow_zero, zpow_zero]
      · rw [off j hj]
    rw [term, term, same, sub_self, norm_zero]
    positivity

/-- Only terms seeing a changed coordinate are charged. The bound is
uniform in the values of all unchanged coordinates in the original disc. -/
theorem eval_change_le (H : Bill e none σ g 0 b F)
    (old : ∀ j, ‖z j‖ ≤ rad e g j) (hz : ∀ j, ‖z j‖ ≤ rad e h j)
    (S : Set J) (off : ∀ j ∉ S, z₀ j = z j) (zero : ∀ j ∈ S, z₀ j = 0)
    (gain : ∀ i ∈ F.support, (∃ j ∈ S, i j ≠ 0) → C + depth e g i ≤ depth e h i) :
    ‖eval σ z F - eval σ z₀ F‖ ≤ exp (b - C) := by
  have ho (j) : ‖z₀ j‖ ≤ rad e g j := by
    by_cases hj : j ∈ S
    · rw [zero j hj, norm_zero]
      exact (rad_pos ..).le
    · rw [off j hj]
      exact old j
  have main := (absolute_norm_eval_le_of_bill_arch H old).1.hasSum
  have base := (absolute_norm_eval_le_of_bill_arch H ho).1.hasSum
  have lim := main.sub base
  change Tendsto (fun s : Finset (J → ℤ) => ∑ i ∈ s, (term σ z F i - term σ z₀ F i))
    atTop (nhds (eval σ z F - eval σ z₀ F)) at lim
  refine le_of_tendsto lim.norm (Eventually.of_forall fun s => ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    term_change_le H hz S off zero gain i).trans ?_)
  rw [← Finset.mul_sum, sub_eq_add_neg, add_comm b, exp_add]
  exact mul_le_mul_of_nonneg_left (H.range rfl s) (exp_pos _).le

theorem eval_deep_le (H : Bill e none σ g 0 b F)
    (hz : ∀ j, ‖z j‖ ≤ rad e h j)
    (gain : ∀ i ∈ F.support, C + depth e g i ≤ depth e h i) :
    ‖eval σ z F‖ ≤ exp (b - C) := by
  have h' : Bill e none σ h 0 (b - C) F := by
    refine H.discount (fun i hi => ⟨H.support i hi, ?_⟩)
    rw [add_zero]
    linarith only [gain i hi]
  exact (absolute_norm_eval_le_of_bill_arch h' hz).2

end SectionConjecture.LogBound.ArcGates
