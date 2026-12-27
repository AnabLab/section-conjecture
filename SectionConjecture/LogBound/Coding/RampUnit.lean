import SectionConjecture.LogBound.Coding.JetUnit

/-!
# The same ramp unit on both lists

Pocode 162–176 and trrank 185–195. A scalar accounts for the fixed
normalization. Retain the ramp and the R-th power of the full
factorial coordinate on every column at every required order.
The inverse has no cost increasing with the size of the factorial.
-/

namespace SectionConjecture.LogBound.Coding.JetUnit

noncomputable section

open Equations.Jet JointPlan.Centres

variable {σ : Type} (d R : ℕ) (z : σ → ℂ) {u j : σ}
  (hu : z u ≠ 0) (hj : z j ≠ 0) (a : ℂˣ)

/-- Scalar times the common unit germ u · j^R. -/
def ramp : (Ambient.Space ℂ σ d)ˣ :=
  Units.map (algebraMap ℂ (Ambient.Space ℂ σ d)).toMonoidHom a *
    coord d z u hu * coord d z j hj ^ R

theorem ramp_val : (ramp d R z hu hj a).val =
    algebraMap ℂ (Ambient.Space ℂ σ d) (a : ℂ) * Ambient.coord d z u *
      Ambient.coord d z j ^ R := rfl

theorem ramp_bound :
    Bound (ramp d R z hu hj a).val (‖(a : ℂ)‖ * (1 + ‖z u‖) * (1 + ‖z j‖) ^ R) :=
  ((constant (a : ℂ)).mul (coord_bound d z u hu)).mul ((coord_bound d z j hj).pow R)

theorem ramp_inverse :
    Bound (ramp d R z hu hj a)⁻¹.val
      (‖(a : ℂ)⁻¹‖ * inversePrice d (z u) * inversePrice d (z j) ^ R) := by
  rw [ramp, mul_inv_rev, mul_inv_rev, mul_comm (coord d z j hj ^ R)⁻¹,
    mul_comm (coord d z u hu)⁻¹, ← inv_pow, ← map_inv, ← Units.val_inv_eq_inv_val]
  exact ((constant (a⁻¹ : ℂˣ).val).mul (coord_inverse d z u hu)).mul ((coord_inverse d z j hj).pow R)

theorem inversePrice_nonneg (x : ℂ) : 0 ≤ inversePrice d x := by
  unfold inversePrice
  positivity

theorem inversePrice_le {x : ℂ} (hx : 1 ≤ ‖x‖) :
    inversePrice d x ≤ d := by
  have h : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx
  refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity) h).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.range d) (fun i _ =>
    pow_le_one₀ (norm_nonneg x⁻¹) h (n := i)))

/-- Uniform bound for both parts of `Conversion.ramp` at the chosen
order. The numerator pays (1+J)^R for J at least one. The inverse
pays only d^R for the same coordinate. -/
theorem ramp_jet {C : ℝ} (hJ : 1 ≤ ‖z j‖)
    (h : ‖(a : ℂ)‖ * (1 + ‖z u‖) * (1 + ‖z j‖) ^ R ≤ C)
    (h' : ‖(a : ℂ)⁻¹‖ * inversePrice d (z u) * d ^ R ≤ C) :
    JetBound C (ramp d R z hu hj a).val ∧ JetBound C (ramp d R z hu hj a)⁻¹.val := by
  refine ⟨(ramp_bound d R z hu hj a).jet h, (ramp_inverse d R z hu hj a).jet ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inversePrice_nonneg d _) (inversePrice_le d hJ) R)
    (mul_nonneg (norm_nonneg _) (inversePrice_nonneg d _))) h'

end
end SectionConjecture.LogBound.Coding.JetUnit
