import SectionConjecture.LogBound.PlaneAnchor.Circle
import SectionConjecture.LogBound.PlaneAnchor.Center
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting

/-!
# Scaled contours and their Puiseux parameters

Scaling a contour by a variable positive radius adds the real logarithm of
the radius to the lifted logarithm. The latter stays uniformly bounded as the
contour parameter varies, so only the radius contributes to the growth budget.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Face.Contour

open OAI.NumberTheory.Transcendence Geo PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable (c : Contour)

/-- Time on the boundary of the disc of radius `r`. -/
def time (r t : ℝ) : ℂ := (r : ℂ) * c.z t

/-- The corresponding lifted Puiseux parameter. -/
def arg (r t : ℝ) : ℂ :=
  ((Real.log r : ℂ) + c.l t) / (2 * Real.pi * Complex.I)

/-- The Puiseux parameter recovers the time at every positive radius. -/
theorem q_arg {r : ℝ} (hr : 0 < r) (t : ℝ) : Puiseux.q (c.arg r t) = c.time r t := by
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Puiseux.q, arg, mul_div_cancel₀ _ hn, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log hr, c.exp_l, time]

/-- The modulus is constant along each contour. -/
theorem norm_time (r t : ℝ) : ‖c.time r t‖ = ‖r‖ := by
  rw [time, norm_mul, c.unit, mul_one, Complex.norm_real]

variable {X : Type} {r : X → ℝ} {g : Growth X}

/-- Joint continuity of time on the base times the contour parameter. -/
theorem continuous_time [TopologicalSpace X] (hr : Continuous r) :
    Continuous (fun x : X × ℝ => c.time (r x.1) x.2) :=
  (Complex.continuous_ofReal.comp (hr.comp continuous_fst)).mul
    (c.continuous_z.comp continuous_snd)

/-- Semialgebraicity of time for a semialgebraic radius. -/
theorem sa_time [SACoord X] (hr : Geo.SA Set.univ r) :
    Geo.SA Set.univ (fun x : X × ℝ => c.time (r x.1) x.2) :=
  hr.pre_fst.ofReal.mul (c.sa.comp Geo.SA.self.snd)

/-- Joint continuity of the chosen lift for positive radii. -/
theorem continuous_arg [TopologicalSpace X] (hr : Continuous r) (hp : ∀ x, 0 < r x) :
    Continuous (fun x : X × ℝ => c.arg (r x.1) x.2) :=
  ((Complex.continuous_ofReal.comp ((hr.log (fun x => (hp x).ne')).comp continuous_fst)).add
    (c.continuous_l.comp continuous_snd)).div_const _

/-- The radius and the time admit the same growth exponent. -/
theorem bound_time (hr : g.Bound r) :
    (liftBound g).Bound (fun x : X × ℝ => c.time (r x.1) x.2) := by
  obtain ⟨k, hk⟩ := hr
  refine ⟨k, fun x => ?_⟩
  rw [norm_time]
  exact hk x.1

/-- The inverse radius and the inverse time admit the same growth exponent. -/
theorem bound_time_inv (hr : g.Bound (fun x => (r x)⁻¹)) :
    (liftBound g).Bound (fun x : X × ℝ => (c.time (r x.1) x.2)⁻¹) := by
  obtain ⟨k, hk⟩ := hr
  refine ⟨k, fun x => ?_⟩
  rw [norm_inv, norm_time, ← norm_inv]
  exact hk x.1

/-- The bounded angular logarithm preserves the growth bound on the lift. -/
theorem bound_arg (hr : g.Bound (fun x => Real.log (r x))) :
    (liftBound g).Bound (fun x : X × ℝ => c.arg (r x.1) x.2) := by
  have hlog : (liftBound g).Bound (fun x : X × ℝ => (Real.log (r x.1) : ℂ)) := by
    obtain ⟨k, hk⟩ := hr
    refine ⟨k, fun x => ?_⟩
    rw [Complex.norm_real]
    exact hk x.1
  have hl : (liftBound g).Bound (fun x : X × ℝ => c.l x.2) := by
    obtain ⟨C, hC⟩ := c.bound
    exact Growth.bounded (c := C) fun x => hC x.2
  simp only [arg, div_eq_mul_inv]
  exact (hlog.add hl).mul (Growth.const _)

end SectionConjecture.LogBound.PlaneAnchor.Face.Contour
