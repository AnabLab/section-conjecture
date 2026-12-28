import SectionConjecture.LogBound.ArcGates.DeepCoordinates
import SectionConjecture.LogBound.PointRoots.Sample

/-!
# Error in the powered marked coordinates

A common sample is compared directly to its centre. For the arc sample
first keep the time coordinate unchanged and clear the remaining slots.
Neither comparison incurs a loss depending on the order of the radical.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointRoots.Sample

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith ArcGates Real

variable {I J K : Type} [Fintype J] [Field K] {N : ℕ}
    {σ : K →+* completedAt none} {e : J → ℕ+} {g h : J → ℝ}
    {z z₀ : J → completedAt none} {E M : ℝ} (A : Sample I N σ z e g)

private theorem scale_displacement {x y : completedAt none} (hx : ‖x‖ ≤ exp M)
    (hy : ‖y‖ ≤ exp (-10 * wild none N - (E + M))) :
    ‖x * y‖ ≤ exp (-E) := by
  rw [norm_mul]
  refine (mul_le_mul hx hy (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, wild_none]
  linarith

theorem value_sub_centre_le (j : I) (hx : ‖σ (A.P j ^ N)‖ ≤ exp M)
    (hz : ∀ t, ‖z t‖ ≤ rad e h t)
    (gain : ∀ i ∈ (A.f j).support, E + M + depth e g i ≤ depth e h i) :
    ‖A.value j - σ (A.P j ^ N)‖ ≤ exp (-E) := by
  rw [value, mul_add, mul_one, add_sub_cancel_left]
  exact scale_displacement hx (eval_deep_le (A.bill j) hz gain)

theorem value_sub_arc_le (j : I) (hx : ‖σ (A.P j ^ N)‖ ≤ exp M)
    (hz : ∀ t, ‖z t‖ ≤ rad e h t)
    (time : J) (same : z₀ time = z time) (clear : ∀ t, t ≠ time → z₀ t = 0)
    (gain : ∀ i ∈ (A.f j).support, (∃ t, t ≠ time ∧ i t ≠ 0) →
      E + M + depth e g i ≤ depth e h i) :
    ‖A.value j - σ (A.P j ^ N) * (1 + eval σ z₀ (A.f j))‖ ≤ exp (-E) := by
  rw [value, ← mul_sub, add_sub_add_left_eq_sub]
  refine scale_displacement hx (eval_change_le (A.bill j) (fun t => (A.strict t).le)
    hz {t | t ≠ time} ?_ clear gain)
  intro t ht
  have eq : t = time := not_not.mp ht
  exact eq.symm ▸ same

variable [CharZero K] [NeZero N]

theorem power_sub_centre_le (j : I) (hx : ‖σ (A.P j ^ N)‖ ≤ exp M)
    (hz : ∀ t, ‖z t‖ ≤ rad e h t)
    (gain : ∀ i ∈ (A.f j).support, E + M + depth e g i ≤ depth e h i) :
    ‖((A.roots (RingHom.id ℂ) j ^ N : ℂˣ) : ℂ) - σ (A.P j ^ N)‖ ≤ exp (-E) := by
  rw [A.power]
  exact A.value_sub_centre_le j hx hz gain

theorem power_sub_arc_le (j : I) (hx : ‖σ (A.P j ^ N)‖ ≤ exp M)
    (hz : ∀ t, ‖z t‖ ≤ rad e h t)
    (time : J) (same : z₀ time = z time) (clear : ∀ t, t ≠ time → z₀ t = 0)
    (gain : ∀ i ∈ (A.f j).support, (∃ t, t ≠ time ∧ i t ≠ 0) →
      E + M + depth e g i ≤ depth e h i) :
    ‖((A.roots (RingHom.id ℂ) j ^ N : ℂˣ) : ℂ) -
      σ (A.P j ^ N) * (1 + eval σ z₀ (A.f j))‖ ≤ exp (-E) := by
  rw [A.power]
  exact A.value_sub_arc_le j hx hz time same clear gain

end SectionConjecture.LogBound.PointRoots.Sample
