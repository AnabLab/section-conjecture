import OAI.NumberTheory.Transcendence.Shared.TatePeriod
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Logarithms at displaced torus coordinates

Take the small logarithm of the ratio, retaining the given initial
branch. Only changed slots need a reciprocal bound. A continuous
marked logarithm agrees with this prescription on a short leg.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence

variable {ι : Type} (z y : ι → ℂˣ) (Z : ι → ℂ)

/-- Lift the displacement by the principal logarithm, keeping the prescribed starting value. -/
def nearbyOutputLog (j : ι) : ℂ :=
  Z j + Complex.log ((y j).val / (z j).val) / tatePeriod

theorem nearbyOutputLog_fixed (j : ι) (h : y j = z j) :
    nearbyOutputLog z y Z j = Z j := by
  rw [nearbyOutputLog, h, div_self (z j).ne_zero, Complex.log_one, zero_div, add_zero]

theorem nearbyOutputLog_exp (j : ι) (hz : Complex.exp (tatePeriod * Z j) = (z j).val) :
    Complex.exp (tatePeriod * nearbyOutputLog z y Z j) = (y j).val := by
  rw [nearbyOutputLog, mul_add, mul_comm tatePeriod (_ / _),
    div_mul_cancel₀ _ tatePeriod_ne_zero, Complex.exp_add, hz,
    Complex.exp_log (div_ne_zero (y j).ne_zero (z j).ne_zero),
    mul_comm, div_mul_cancel₀ _ (z j).ne_zero]

/-- One extra unit of linear depth pays for any reciprocal bounded
by exp k. Neither the initial branch nor its argument is restricted. -/
theorem nearbyOutputLog_sub_le {x k : ℝ} (hx : 1 ≤ x) (j : ι)
    (inv : ‖(z j).val⁻¹‖ ≤ Real.exp k)
    (diff : ‖(y j).val - (z j).val‖ ≤ Real.exp (-(x + k))) :
    ‖nearbyOutputLog z y Z j - Z j‖ ≤ Real.exp (-x) := by
  let w := ((y j).val - (z j).val) * (z j).val⁻¹
  have ratio : (y j).val / (z j).val = 1 + w := by
    dsimp only [w]
    rw [sub_mul, mul_inv_cancel₀ (z j).ne_zero, add_comm, sub_add_cancel, div_eq_mul_inv]
  have bound : ‖w‖ ≤ Real.exp (-x) := by
    dsimp only [w]
    rw [norm_mul]
    refine (mul_le_mul diff inv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have half : ‖w‖ ≤ 1 / 2 := by
    refine bound.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp x])
  have period : 3 / 2 ≤ ‖tatePeriod‖ := by
    rw [tatePeriod, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  rw [nearbyOutputLog, add_sub_cancel_left, ratio, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr tatePeriod_ne_zero), mul_comm (Real.exp _)]
  exact (Complex.norm_log_one_add_half_le_self half).trans
    (mul_le_mul period bound (norm_nonneg _) (norm_nonneg _))

/-- Finite neighbourhood tests at the original algebraic point
suffice to keep the whole perturbed leg in the logarithm chart. -/
theorem ratio_lt_one_of_disc {a w : ℂ} {v : ℂˣ} {r : ℝ} (radius : 3 * r ≤ ‖a‖)
    (hw : dist w a < r) (hv : dist v.val a < r) :
    ‖w / v.val - 1‖ < 1 := by
  have triangle := dist_triangle_right w v.val a
  have lower := norm_le_norm_sub_add a v.val
  rw [norm_sub_rev] at lower
  rw [div_sub_one v.ne_zero, norm_div, div_lt_iff₀ (norm_pos_iff.mpr v.ne_zero), one_mul]
  simp only [dist_eq_norm] at hw hv triangle
  linarith

/-- Identify the branch on a marked leg, oriented from the ideal
location a to the physical location b. The leg need not be injective. -/
theorem nearbyOutputLog_through {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (j : ι) (a b : T) (F : T → ℂ) (cont : Continuous F)
    (start : tatePeriod * Z j = F a)
    (ha : Complex.exp (F a) = (z j).val) (hb : Complex.exp (F b) = (y j).val)
    (small : ∀ t, ‖Complex.exp (F t) / (z j).val - 1‖ < 1) :
    tatePeriod * nearbyOutputLog z y Z j = F b := by
  let L := fun t => Complex.log (Complex.exp (F t) / (z j).val)
  have cl : Continuous L := ((Complex.continuous_exp.comp cont).div_const _).clog (fun t => by
    have h := Complex.mem_slitPlane_of_norm_lt_one (small t)
    rwa [add_comm, sub_add_cancel] at h)
  have eq : (fun t => F a + L t) = F := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (continuous_const.add cl) cont ?_ a ?_
    · funext t
      apply Subtype.ext
      change Complex.exp (F a + L t) = Complex.exp (F t)
      dsimp only [L]
      rw [Complex.exp_add, ha, Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) (z j).ne_zero),
        mul_comm, div_mul_cancel₀ _ (z j).ne_zero]
    · change F a + L a = F a
      dsimp only [L]
      rw [ha, div_self (z j).ne_zero, Complex.log_one, add_zero]
  rw [nearbyOutputLog, mul_add, start, mul_comm tatePeriod (_ / _),
    div_mul_cancel₀ _ tatePeriod_ne_zero, ← hb]
  exact congrFun eq b

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
