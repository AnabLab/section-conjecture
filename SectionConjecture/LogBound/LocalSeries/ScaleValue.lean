import SectionConjecture.LogBound.InverseChart.ScaledSystem
import SectionConjecture.LogBound.LocalSeries.DiskGerm

/-!
# Moving a scale between the function and the argument

Trperiod 779–855. Integral bounds after scaling give a positive
radius for the unscaled series. Moving the scale back to the series
does not change the terms in the sum used by the digit construction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

open InverseChart MvPowerSeries OAI.NumberTheory.Transcendence.PolyAction

variable {k K J : Type} [Field k] [NormedField K] {ψ : k →+* K} {a : k}
  {f : MvPowerSeries J k}

theorem of_scaled [IsUltrametricDist K] (ha : a ≠ 0)
    (h : ∀ d, d ≠ 0 → ‖ψ (coeff d (scale J a f))‖ ≤ 1) : f ∈ convergent ψ J := by
  refine ⟨‖ψ a‖, norm_pos_iff.mpr ((map_ne_zero_iff _ ψ.injective).mpr ha),
    max ‖ψ (constantCoeff f)‖ 1, fun d => ?_⟩
  by_cases hd : d = 0
  · rw [hd, map_zero, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
    exact le_max_left ..
  have he := h d hd
  rw [scale_coeff, map_mul, map_pow, norm_mul, norm_pow, mul_comm] at he
  exact he.trans (le_max_right ..)

theorem evaluate_scale [Fintype J] (ha : a ≠ 0) {x : J → K} {y : K} :
    Evaluates ψ (fun j => x j / ψ a) (scale J a f) y ↔ Evaluates ψ x f y := by
  have h (d : J →₀ ℕ) : ψ (coeff d (scale J a f)) * monoEval d (fun j => x j / ψ a) =
      ψ (coeff d f) * monoEval d x := by
    rw [scale_coeff, map_mul, map_pow, monoEval_prod, monoEval_prod]
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    rw [mul_comm, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _
      ((map_ne_zero_iff _ ψ.injective).mpr ha)), mul_comm]
  simp only [Evaluates, h]

theorem var_mem [IsUltrametricDist K] (i : J) : X i ∈ convergent ψ J := by
  classical
  refine ⟨1, zero_lt_one, 1, fun d => ?_⟩
  rw [coeff_X, one_pow, mul_one]
  split <;> simp

end SectionConjecture.LogBound.LocalSeries
