import SectionConjecture.LogBound.PlaneAnchor.Smoothing
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring

/-!
# A logarithm along a circular turn

Keep the chosen initial logarithm of the neck parameter. Along a small circle
the unit contributes the change in its local logarithm, which vanishes on
return. The base coordinate contributes one positive turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology
open scoped unitInterval

/-- The positively oriented circle based at w. -/
def turnParameter (w : ℂ) : C(I, ℂ) :=
  ⟨fun t => w * Complex.exp (spin * (t : ℂ)), by fun_prop⟩

/-- The turn starts at the chosen point. -/
@[simp] theorem turnParameter_zero (w : ℂ) : turnParameter w 0 = w := by
  simp [turnParameter]

/-- The base point returns after one positive turn. -/
@[simp] theorem turnParameter_one (w : ℂ) : turnParameter w 1 = w := by
  simp [turnParameter, spin, Complex.exp_two_pi_mul_I]

/-- The lifted turn has constant radius. -/
@[simp] theorem norm_turnParameter (w : ℂ) (t : I) : ‖turnParameter w t‖ = ‖w‖ := by
  change ‖w * Complex.exp (spin * (t : ℂ))‖ = _
  rw [norm_mul, Complex.norm_exp]
  simp [spin]

/-- Every sufficiently small turn stays in the prescribed neighbourhood. -/
theorem eventually_turnParameter {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0 : ℂ), P z) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t : I, P (turnParameter w t) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun w hw t => hball _ ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, norm_turnParameter] using hw

/-- For fixed nonzero endpoints, a single radius works for every choice of
initial sheet. The logarithm remains in the open left half-plane, so each
intermediate neck is a nondegenerate cylinder. -/
theorem turn_log {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ L₀ : ℂ, Complex.exp L₀ = w * H w / (u * v) →
      ∃ L : C(I, ℂ), L 0 = L₀ ∧ L 1 = L₀ + spin ∧
        ∀ t, u * v * Complex.exp (L t) =
          turnParameter w t * H (turnParameter w t) ∧ (L t).re < 0 := by
  obtain ⟨l, hl, -, he⟩ := log_unit hH (Complex.exp_log h0)
  have hc : ContinuousAt (fun z : ℂ => z * H z / (u * v)) 0 :=
    (continuousAt_id.mul hH.continuousAt).div_const _
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z * H z / (u * v)‖ < 1 :=
    hc.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ) * H 0 / (u * v)‖ < 1 by simp))
  have hall := eventually_turnParameter (hl.eventually_analyticAt.and (he.and hs))
  filter_upwards [hall.filter_mono nhdsWithin_le_nhds] with w hw
  intro L₀ hL₀
  have hlw : Complex.exp (l w) = H w := by
    simpa only [turnParameter_zero] using (hw 0).2.1
  have cl : Continuous (fun t : I => l (turnParameter w t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hw t).1.continuousAt.comp (f := fun s : I => turnParameter w s)
      (turnParameter w).continuous.continuousAt
  let z : C(I, ℂ) := ⟨fun t => L₀ + spin * (t : ℂ), by fun_prop⟩
  let L : C(I, ℂ) :=
    ⟨fun t => z t + l (turnParameter w t) - l w, (z.continuous.add cl).sub continuous_const⟩
  have hL (t : I) : Complex.exp (L t) =
      turnParameter w t * H (turnParameter w t) / (u * v) := by
    change Complex.exp (L₀ + spin * (t : ℂ) + l (turnParameter w t) - l w) = _
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, hL₀, (hw t).2.1]
    apply (div_eq_iff (Complex.exp_ne_zero (l w))).mpr
    rw [hlw]
    simp only [turnParameter, ContinuousMap.coe_mk, div_eq_mul_inv]
    ring
  refine ⟨L, ?_, ?_, fun t => ?_⟩
  · simp [L, z]
  · simp [L, z]
  · constructor
    · rw [hL, mul_div_cancel₀ _ (mul_ne_zero hu hv)]
    · apply Real.exp_lt_one_iff.mp
      rw [← Complex.norm_exp, hL]
      exact (hw t).2.2

end SectionConjecture.LogBound.PlaneAnchor.Node
