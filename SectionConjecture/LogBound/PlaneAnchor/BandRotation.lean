import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Path

/-!
# A turn of the parameter in the local equation UV = s

The motion agrees at both ends with the exterior lift that keeps
the larger coordinate. At time one the first coordinate has turned
by the prescribed fraction of one turn.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing
open scoped unitInterval

/-- The profile is zero at the large end of the first coordinate and
one at the small end. The agreement on the outer band is for all times. -/
theorem band_rotation {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : s < r ^ 2 / 16) :
    ∃ (ρ : C(ℝ, ℝ)) (Q : C((ℂ × ℂ) × I, ℂ × ℂ)),
      ρ r = 0 ∧ ρ (s / r) = 1 ∧
      ∀ z : ℂ × ℂ, z.1 * z.2 = (s : ℂ) →
      Q (z, 0) = z ∧
      (Q (z, 1)).1 = z.1 * (Circle.exp (2 * Real.pi * ρ ‖z.1‖) : ℂ) ∧
      ∀ t : I,
        let w := (s : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)
        (Q (z, t)).1 * (Q (z, t)).2 = w ∧ ‖Q (z, t)‖ = ‖z‖ ∧
        (r / 2 ≤ ‖z‖ →
          Q (z, t) = if ‖z.1‖ < ‖z.2‖ then (w / z.2, z.2) else (z.1, w / z.1)) := by
  -- the profile: zero from `r / 4` on and one up to `r / 8`
  let ρ : C(ℝ, ℝ) := ⟨fun x => max 0 (min 1 (2 - 8 * x / r)),
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul continuous_id).div_const r)))⟩
  have hρ0 {x : ℝ} (hx : r / 4 ≤ x) : ρ x = 0 := by
    have h8 : 2 ≤ 8 * x / r := by
      rw [le_div_iff₀ hr]
      linarith
    exact max_eq_left (min_le_of_right_le (by linarith))
  have hρ1 {x : ℝ} (hx : x ≤ r / 8) : ρ x = 1 := by
    have h8 : 8 * x / r ≤ 1 := by
      rw [div_le_iff₀ hr]
      linarith
    change max 0 (min 1 (2 - 8 * x / r)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  -- the motion: turn the two coordinates by complementary shares of the full turn
  let Q : C((ℂ × ℂ) × I, ℂ × ℂ) :=
    ⟨fun p => (p.1.1 * (Circle.exp (2 * Real.pi * ((p.2 : ℝ) * ρ ‖p.1.1‖)) : ℂ),
      p.1.2 * (Circle.exp (2 * Real.pi * ((p.2 : ℝ) * (1 - ρ ‖p.1.1‖))) : ℂ)), by fun_prop⟩
  have hQ (z : ℂ × ℂ) (t : I) : Q (z, t) =
      (z.1 * (Circle.exp (2 * Real.pi * ((t : ℝ) * ρ ‖z.1‖)) : ℂ),
        z.2 * (Circle.exp (2 * Real.pi * ((t : ℝ) * (1 - ρ ‖z.1‖))) : ℂ)) := rfl
  have hsr : s / r ≤ r / 8 := by
    rw [div_le_iff₀ hr]
    nlinarith
  refine ⟨ρ, Q, hρ0 (by linarith), hρ1 hsr, fun z hz => ⟨?_, ?_, fun t => ?_⟩⟩
  · rw [hQ]
    simp
  · rw [hQ]
    simp
  intro w
  -- the two turns multiply to the full turn
  have hexp : (Circle.exp (2 * Real.pi * ((t : ℝ) * ρ ‖z.1‖)) : ℂ) *
      (Circle.exp (2 * Real.pi * ((t : ℝ) * (1 - ρ ‖z.1‖))) : ℂ) =
      (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    ring
  refine ⟨?_, ?_, fun hz' => ?_⟩
  · change (Q (z, t)).1 * (Q (z, t)).2 = (s : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)
    rw [hQ, ← hexp, ← hz]
    ring
  · rw [hQ, Prod.norm_mk, Prod.norm_def, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
      mul_one, mul_one]
  -- on the outer band the profile is zero or one, according to the larger coordinate
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hzz : z.1 * z.2 ≠ 0 := by
    rw [hz]
    exact hs'
  have h1 : z.1 ≠ 0 := left_ne_zero_of_mul hzz
  have h2 : z.2 ≠ 0 := right_ne_zero_of_mul hzz
  have hn : ‖z.1‖ * ‖z.2‖ = s := by
    rw [← norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [hQ]
  split_ifs with hlt
  · have hz2 : r / 2 ≤ ‖z.2‖ := by
      rw [Prod.norm_def, max_eq_right hlt.le] at hz'
      exact hz'
    have hz1 : ‖z.1‖ ≤ r / 8 := by
      nlinarith [mul_le_mul_of_nonneg_left hz2 (norm_nonneg z.1)]
    simp only [hρ1 hz1, mul_one, sub_self, mul_zero, Circle.exp_zero, Circle.coe_one]
    refine Prod.ext ?_ rfl
    show z.1 * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) =
      (s : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) / z.2
    rw [← hz, mul_right_comm z.1 z.2, mul_div_cancel_right₀ _ h2]
  · have hz1 : r / 4 ≤ ‖z.1‖ := by
      rw [Prod.norm_def, max_eq_left (not_lt.mp hlt)] at hz'
      linarith
    simp only [hρ0 hz1, mul_zero, sub_zero, mul_one, Circle.exp_zero, Circle.coe_one]
    refine Prod.ext rfl ?_
    show z.2 * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) =
      (s : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) / z.1
    rw [← hz, mul_comm z.1 z.2, mul_right_comm z.2 z.1, mul_div_cancel_right₀ _ h1]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
