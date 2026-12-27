import SectionConjecture.LogBound.Coding.SharedExpansion
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The brackets in the extra arc terms

Pocode 85–133. Put the truncation through degree n into the time
slot. Reading the resulting polynomial in any jet ring gives the
Taylor polynomial evaluated on the displaced time coordinate.
-/

namespace SectionConjecture.LogBound.Coding.Brackets

noncomputable section

open MvPolynomial Real Finset
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (S : Type) {F : Type} [Field F] (f : PowerSeries F) (n : ℕ)

/-- The n-th coefficient is included, also when n = 0. -/
def bracket : MvPolynomial (Option S) F :=
  ∑ i ∈ range (n + 1), monomial (Finsupp.single none i) (PowerSeries.coeff i f)

/-- The cutoff bounds the total degree, including all point slots. -/
theorem degree : (bracket S f n).totalDegree ≤ n := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_monomial_le ..).trans ?_
  change Finsupp.degree (Finsupp.single (none : Option S) i) ≤ n
  rw [Finsupp.degree_single]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

/-- Clearing the series coefficients clears the whole polynomial. -/
theorem integral {D : ℕ} (h : ∀ i ≤ n, IsIntegral ℤ (D * PowerSeries.coeff i f))
    (m : Option S →₀ ℕ) : IsIntegral ℤ (D * (bracket S f n).coeff m) := by
  classical
  change IsIntegral ℤ (D * AddMonoidAlgebra.coeff (bracket S f n) m)
  rw [bracket, coeff_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun i hi => ?_
  rw [coeff_monomial]
  split
  · exact h i (Nat.le_of_lt_succ (mem_range.mp hi))
  · rw [mul_zero]
    exact isIntegral_zero

/-- The number of coefficients costs at most n in the logarithmic bound. -/
theorem bound [CharZero F] (σ : F →ₐ[ℚ] ℂ) {B L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ i : ℕ, ‖σ (PowerSeries.coeff i f)‖ ≤ exp (B + L * i)) :
    ‖map σ.toRingHom (bracket S f n)‖ ≤ exp (n + (B + L * n)) := by
  rw [bracket, map_sum, exp_add (n : ℝ)]
  refine (norm_sum_le ..).trans ?_
  refine (sum_le_card_nsmul _ _ (exp (B + L * n)) fun i hi => ?_).trans ?_
  · rw [map_monomial, norm_monomial]
    exact (ha i).trans (exp_le_exp.mpr (add_le_add_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) hL) B))
  · rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

/-- The bracket acts on the time slot alone, in any target ring. -/
theorem read {A : Type} [CommRing A] (ι : F →+* A) (z : Option S → A) :
    eval z (map ι (bracket S f n)) =
      (PowerSeries.trunc (n + 1) f).eval₂ ι (z none) := by
  simp only [bracket, map_sum, map_C, map_X, ← C_mul_X_pow_eq_monomial,
    map_mul, map_pow, eval_C, eval_X, PowerSeries.trunc_apply, Nat.Ico_zero_eq_range,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

end
end SectionConjecture.LogBound.Coding.Brackets
