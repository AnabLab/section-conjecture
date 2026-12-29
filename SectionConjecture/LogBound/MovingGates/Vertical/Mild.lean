import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Poles
import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.Blaschke

/-!
# Vertical pole estimates in the translated line coordinate

At a hole of the inverse disk in trcal 289–312 and [M] 8121–8227 the moving
line parameter is `c + B.cp / z`. For the norm and for separation from the
punctures, clear the same denominator. The numerators for separation are
affine and have nonzero constant term.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Transport Exterior LocalStep.EndpointData
open Filter Real
open scoped Topology

/-- All sufficiently close points except the hole itself are allowed.
Compare the private `field_nbhd` in OAI's Continuation.SheetLifts. -/
theorem eventually_field (B : BlaschkeData) {u : ℂ} (hu : u ∈ B.holes) :
    ∀ᶠ z in 𝓝[≠] u, z ∈ B.field := by
  have inside := Metric.isOpen_ball.mem_nhds (B.small u hu)
  filter_upwards [mem_nhdsWithin_of_mem_nhds inside,
    show (B.holes : Set ℂ)ᶜ ∈ 𝓝[≠] u from nhdsNE_le_cofinite u (by simp)] with z hz hn
  exact ⟨Metric.ball_subset_closedBall hz, hn⟩

/-- The order-two estimate of `EndpointData.mild_ratio` is unchanged
by translation of the line coordinate, even at the pole of the ratio. -/
theorem mild_translate (C : PuncturedLineData ℂ) (c u r : ℂ) (hr : r ≠ 0) :
    ∀ᶠ z in 𝓝[≠] u, Mild C (2 * t u z) (c + r / z) := by
  have above := linear u 0 1 (.inr one_ne_zero)
    (f := fun z => ‖c * z + r‖) (by fun_prop)
  have below := eventually_all.mpr fun i : ↥C.holes =>
    linear u r (i - c) (.inl hr) continuous_norm
  filter_upwards [above, below, eventually_mem_nhdsWithin] with z hn hd hz
  simp only [mul_one, zero_sub, norm_neg] at hn
  have pos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hn
  have nz := norm_pos_iff.mp pos
  rw [show c + r / z = (c * z + r) / z by field_simp]
  constructor
  · rw [norm_div, div_le_iff₀ pos, ← inv_mul_le_iff₀ (exp_pos _), ← exp_neg, factor hz]
    exact hn.le
  intro i hi
  rw [dist_eq_norm, factor hz, div_sub' nz, norm_div, le_div_iff₀ pos,
    show c * z + r - z * i = r - z * (i - c) by ring]
  exact (hd ⟨i, hi⟩).le

end
end SectionConjecture.LogBound.MovingGates.Vertical
