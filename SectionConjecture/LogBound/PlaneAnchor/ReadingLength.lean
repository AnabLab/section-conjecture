import SectionConjecture.LogBound.PlaneAnchor.ChartPeriods

/-!
# Coordinate bounds on both paths of a reading

The exponential of the crossing increment is small on every logarithmic
sheet near time zero. Both the crossing and its positive waist stay in the
same closed box and satisfy the same product equation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Reading

open Filter Topology Set

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {C : Chart S G} {p : S} {g : G}
  {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {u v c : ℂ} (R : Reading C p g B u v c)

include R in
private theorem scale_bounds :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ‖y.2.2 * (C.h y / (u * v))‖ < 1 ∧
      u * v * (y.2.2 * (C.h y / (u * v))) = y.2.2 * C.h y := by
  have hn : u * v ≠ 0 := by
    intro e
    exact Complex.exp_ne_zero _ (R.unit.self_of_nhds.trans (by rw [e, div_zero]))
  have ct : ContinuousAt (fun y : S × G × ℂ => y.2.2 * Complex.exp (R.log y)) (p, g, 0) :=
    continuousAt_snd.snd.mul R.regular.continuousAt.cexp
  filter_upwards [R.unit, ct.norm.eventually (gt_mem_nhds (show
    ‖(0 : ℂ) * Complex.exp (R.log (p, g, 0))‖ < 1 by simp))] with y he hb
  refine ⟨by rw [← he]; exact hb, ?_⟩
  rw [mul_left_comm, mul_div_cancel₀ _ hn]

/-- The crossing has strictly negative real increment on every nearby sheet.
Its exponential scales the product of the cuts to the smoothing parameter. -/
theorem length :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ τ : ℂ, Complex.exp (spin * τ) = y.2.2 →
      (spin * τ + R.log y).re < 0 ∧
      Complex.exp (spin * τ + R.log y) = y.2.2 * (C.h y / (u * v)) ∧
      u * v * Complex.exp (spin * τ + R.log y) = y.2.2 * C.h y := by
  filter_upwards [R.unit, R.scale_bounds] with y he hb
  intro τ hτ
  have e : Complex.exp (spin * τ + R.log y) = y.2.2 * (C.h y / (u * v)) := by
    rw [Complex.exp_add, hτ, he]
  refine ⟨Real.exp_lt_one_iff.mp ?_, e, e ▸ hb.2⟩
  rw [← Complex.norm_exp, e]
  exact hb.1

/-- The entire crossing lies on the prescribed fibre inside the box of the two cuts. -/
theorem crossing_bounds :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ τ : ℂ, Complex.exp (spin * τ) = y.2.2 →
      ∀ t ∈ Icc (0 : ℝ) 1, let z := traverse u v (spin * τ + R.log y) t
        z.1 * z.2 = y.2.2 * C.h y ∧ ‖z‖ ≤ max ‖u‖ ‖v‖ := by
  filter_upwards [R.length] with y hy
  intro τ hτ t ht
  obtain ⟨hl, _, he⟩ := hy τ hτ
  obtain ⟨h, hu, hv⟩ := traverse_bounds u v _ hl.le ht
  exact ⟨h.trans he, max_le_max hu hv⟩

include R in
/-- The waist stays on the same fibre in the same box, even at time zero. -/
theorem waist_bounds :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ t ∈ Icc (0 : ℝ) 1,
      let z := traverse u (v * (y.2.2 * (C.h y / (u * v)))) spin t
      z.1 * z.2 = y.2.2 * C.h y ∧ ‖z‖ ≤ max ‖u‖ ‖v‖ := by
  filter_upwards [R.scale_bounds] with y hy
  intro t ht
  obtain ⟨h, hu, hv⟩ := traverse_bounds u (v * (y.2.2 * (C.h y / (u * v)))) spin
    (by simp [spin]) ht
  refine ⟨h.trans ?_, max_le_max hu (hv.trans ?_)⟩
  · rw [spin, Complex.exp_two_pi_mul_I, mul_one, ← mul_assoc, hy.2]
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy.1.le

end SectionConjecture.LogBound.PlaneAnchor.Node.Reading
