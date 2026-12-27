import SectionConjecture.LogBound.KummerPanel.MobiusRoot
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Sector
import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analytic branch of the change of roots

Use the logarithm of the denominator near 1 and the prescribed
logarithm of the numerator multiplier. Their difference translates
the logarithmic coordinate of the first sector.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter PowerSeries
open scoped Topology Real

def bent (y z w : ℂ) : ℂ :=
  w + z / (2 * π * Complex.I) + -Complex.log (1 + (y-1) * q w) / (2 * π * Complex.I)

def unitRoot (y : ℂ) (m : ℕ+) (ξ : ℂ) :=
  Complex.exp (-Complex.log (1 + (y-1) * ξ ^ (m : ℕ)) / (m : ℕ))

def parameter (y z : ℂ) (m : ℕ+) (ξ : ℂ) :=
  Complex.exp (z / (m : ℕ)) * ξ * unitRoot y m ξ

variable (y z : ℂ) (m : ℕ+)

theorem bent_q (hz : Complex.exp z = y) (w : ℂ) (hw : 1 + (y-1) * q w ≠ 0) :
    q (bent y z w) = y * q w / (1 + (y-1) * q w) := by
  have e (a : ℂ) : q (a / (2 * π * Complex.I)) = Complex.exp a := by
    rw [q, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero]
  rw [bent, q_add, q_add, e, e, hz, Complex.exp_neg, Complex.exp_log hw, mul_comm y,
    div_eq_mul_inv]

theorem bent_step (w : ℂ) : bent y z (w + 1) = bent y z w + 1 := by
  rw [bent, bent, q_add_one]
  abel

theorem unitRoot_analytic : AnalyticAt ℂ (unitRoot y m) 0 := by
  have a : AnalyticAt ℂ (fun ξ : ℂ => 1 + (y-1) * ξ ^ (m : ℕ)) 0 :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow _))
  exact ((a.clog (by simp [zero_pow m.pos.ne'])).neg.div_const).cexp

theorem parameter_analytic : AnalyticAt ℂ (parameter y z m) 0 :=
  (analyticAt_const.mul analyticAt_id).mul (unitRoot_analytic y m)

@[simp] theorem parameter_zero : parameter y z m 0 = 0 := by simp [parameter]

theorem parameter_ne {ξ : ℂ} (h : ξ ≠ 0) : parameter y z m ξ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h) (Complex.exp_ne_zero _)

theorem parameter_lim : Tendsto (parameter y z m) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have h : Tendsto (parameter y z m) (𝓝 0) (𝓝 0) := by
    simpa using (parameter_analytic y z m).continuousAt.tendsto
  exact tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with ξ h using parameter_ne y z m h⟩

theorem parameter_q (w : ℂ) :
    parameter y z m (q (w / (m : ℕ))) = q (bent y z w / (m : ℕ)) := by
  have e (a : ℂ) : q (a / (2 * π * Complex.I) / (m : ℕ)) = Complex.exp (a / (m : ℕ)) := by
    rw [q, ← mul_div_assoc, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero]
  rw [bent, add_div, add_div, q_add, q_add, e, e, parameter, unitRoot, q_div_pow, mul_comm
    (Complex.exp (z / (m : ℕ)))]

theorem unitRoot_series :
    constantCoeff (taylorSeries 0 (unitRoot y m)) = 1 ∧
    taylorSeries 0 (unitRoot y m) ^ (m : ℕ) * denominator y m = 1 := by
  let d (ξ : ℂ) := 1 + (y-1) * ξ ^ (m : ℕ)
  have a : AnalyticAt ℂ d 0 := analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow _))
  have hd : taylorSeries 0 d = denominator y m := by
    unfold d
    have a₁ : AnalyticAt ℂ (fun ξ : ℂ => (y-1) * ξ ^ (m : ℕ)) 0 :=
      analyticAt_const.mul (analyticAt_id.pow _)
    rw [taylorSeries_fun_add analyticAt_const a₁,
      taylorSeries_const_mul, taylorSeries_fun_pow (f := fun ξ : ℂ => ξ) analyticAt_id]
    simp [denominator]
  have eq : (fun ξ => unitRoot y m ξ ^ (m : ℕ) * d ξ) =ᶠ[𝓝 0] 1 := by
    filter_upwards [a.continuousAt.eventually_ne (show d 0 ≠ 0 by simp [d, zero_pow m.pos.ne'])]
      with ξ hξ
    change Complex.exp (-Complex.log (d ξ) / (m : ℕ)) ^ (m : ℕ) * d ξ = 1
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr m.pos.ne'),
      Complex.exp_neg, Complex.exp_log hξ, inv_mul_cancel₀ hξ]
  refine ⟨by simp [unitRoot, zero_pow m.pos.ne'], ?_⟩
  have h := taylorSeries_congr eq
  have a₂ : AnalyticAt ℂ (fun ξ => unitRoot y m ξ ^ (m : ℕ)) 0 := (unitRoot_analytic y m).pow _
  rwa [taylorSeries_fun_mul a₂ a,
    taylorSeries_fun_pow (unitRoot_analytic y m), hd, taylorSeries_one] at h

theorem parameter_series :
    taylorSeries 0 (parameter y z m) =
      C (Complex.exp (z / (m : ℕ))) * X * taylorSeries 0 (unitRoot y m) := by
  unfold parameter
  have a : AnalyticAt ℂ (fun ξ : ℂ => Complex.exp (z / (m : ℕ)) * ξ) 0 :=
    analyticAt_const.mul analyticAt_id
  rw [taylorSeries_fun_mul a (unitRoot_analytic y m),
    taylorSeries_const_mul]
  simp

end SectionConjecture.LogBound.KummerPanel
