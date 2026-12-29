import SectionConjecture.LogBound.MovingGates.DigitRecurrence

/-!
# The boundary remainder of the digit expansion

Trperiod 824–840. The Taylor coefficient in degree j after n
digits differs from the target by the j-th coefficient of the
n-th remainder multiplied by (θ + ε) to the n-th power.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds PowerSeries Finset Filter
open scoped Topology

variable {A K : Type} [CommRing A] [Field K] (φ : A →+* K) {t x : A}
  {w : ℕ → ℕ → A} {e : ℕ → A} {b : ℕ}

/-- The remainder series over the target field. -/
def residual (t : A) (w : ℕ → ℕ → A) (n : ℕ) : PowerSeries K :=
  (X + C (φ t)) ^ n * mk (fun i => φ (w n i))

/-- Remove one digit. Only the first b coefficients are compared. -/
theorem residual_step
    (h : ∀ n, ∀ j < b, w n j = (if j = 0 then e n else 0) + shift t (w (n + 1)) j)
    (n j : ℕ) (hj : j < b) :
    PowerSeries.coeff j (residual φ t w n) =
      PowerSeries.coeff j ((X + C (φ t)) ^ n) * φ (e n) +
        PowerSeries.coeff j (residual φ t w (n + 1)) := by
  have he (i) (hi : i < b) :
      PowerSeries.coeff i (mk fun k => φ (w n k)) =
        PowerSeries.coeff i (C (φ (e n)) +
          (X + C (φ t)) * mk fun k => φ (w (n + 1) k)) := by
    rw [coeff_mk, h n i hi, add_mul, map_add, map_add, coeff_C,
      map_add, coeff_C_mul, coeff_mk]
    cases i with
    | zero => simp [shift]
    | succ i =>
      rw [coeff_succ_X_mul, coeff_mk]
      simp [shift, add_comm]
  rw [residual, residual, ← coeff_mul_C, pow_succ, mul_assoc, ← map_add, ← mul_add,
    coeff_mul, coeff_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [he _ (lt_of_le_of_lt (le_of_add_le_right
    (HasAntidiagonal.mem_antidiagonal.mp hz).le) hj)]

/-- The first n digits plus the boundary remainder equal the target. -/
theorem residual_sum (h0 : w 0 = fun j => if j = 0 then x else 0)
    (h : ∀ n, ∀ j < b, w n j = (if j = 0 then e n else 0) + shift t (w (n + 1)) j)
    (n j : ℕ) (hj : j < b) :
    (∑ k ∈ range n, PowerSeries.coeff j ((X + C (φ t)) ^ k) * φ (e k)) +
      PowerSeries.coeff j (residual φ t w n) = if j = 0 then φ x else 0 := by
  induction n with
  | zero => simp [residual, h0, apply_ite φ]
  | succ n ih => rw [sum_range_succ, add_assoc, ← residual_step φ h n j hj, ih]

variable {θ : qbar} {v : Emb qbar}

/-- The shifted power has the binomial coefficients used in `Jet.partialSum`. -/
theorem power_coeff (v : Emb qbar) (θ : qbar) (n j : ℕ) :
    PowerSeries.coeff j ((X + C (v.cHom θ)) ^ n) = v.cHom (Jet.term θ n j) := by
  have h := Polynomial.coeff_X_add_C_pow (v.cHom θ) n j
  rw [← Polynomial.coeff_coe] at h
  simpa only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C,
    Jet.term, map_mul, map_natCast, map_pow, mul_comm] using h

theorem residual_limit (σ : A →+* completedAt v.base) (ht : σ t = v.cHom θ)
    (hv : v.base ≠ none) (hθ : v.abv θ < 1) (hb : ∀ i : A, ‖σ i‖ ≤ 1)
    (w : ℕ → ℕ → A) (j : ℕ) :
    Tendsto (fun n => PowerSeries.coeff j (residual σ t w n)) atTop (𝓝 0) := by
  simp_rw [residual, coeff_mul, coeff_mk, ht, power_coeff]
  rw [show (0 : completedAt v.base) = ∑ _z ∈ antidiagonal j, (0 : completedAt v.base)
    from (sum_const_zero).symm]
  refine tendsto_finsetSum _ fun z _ => ?_
  refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_)
    (show Tendsto (fun n => v.abv θ ^ (n - z.1)) atTop (𝓝 0) from
      (tendsto_pow_atTop_nhds_zero_of_lt_one (v.abv.nonneg θ) hθ).comp
        (tendsto_sub_atTop_nat z.1))
  rw [norm_mul, v.norm_cHom]
  refine (mul_le_of_le_one_right (v.abv.nonneg _) (hb _)).trans ?_
  rw [Jet.term, map_mul, map_pow]
  exact mul_le_of_le_one_left (pow_nonneg (v.abv.nonneg _) _)
    ((Emb.isIntegral_iff _).mp (isIntegral_natCast _) v hv)

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
