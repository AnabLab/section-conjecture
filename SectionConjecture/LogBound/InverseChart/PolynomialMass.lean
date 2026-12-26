import SectionConjecture.LogBound.InverseChart.Convolution
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial multipliers in the absolute sums

Trperiod 779–795. Once the unknowns have truncated absolute sums
at most one, a fixed polynomial in them costs at most the sum of
the absolute values of its coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries Finset

variable {k J σ : Type} [Field k] [Finite J] (v : AbsoluteValue k ℝ) {r : ℝ}

theorem mass_one (n : ℕ) : mass v r n (1 : MvPowerSeries J k) = 1 := by
  classical
  simp [mass, coeff_one, apply_ite v, ite_mul]

private theorem unit_prod (hr : 0 ≤ r) {n : ℕ} (s : Finset σ) (f : σ → MvPowerSeries J k)
    (hf : ∀ i, mass v r n (f i) ≤ 1) : mass v r n (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, mass_one]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (mass_mul v hr _ _ _).trans
      ((mul_le_of_le_one_left (mass_nonneg v hr _ _) (hf i)).trans ih)

private theorem unit_pow (hr : 0 ≤ r) {n : ℕ} {f : MvPowerSeries J k}
    (hf : mass v r n f ≤ 1) (m : ℕ) : mass v r n (f ^ m) ≤ 1 := by
  induction m with
  | zero => rw [pow_zero, mass_one]
  | succ m ih =>
    rw [pow_succ]
    exact (mass_mul v hr _ _ _).trans ((mul_le_of_le_one_left (mass_nonneg v hr _ _) ih).trans hf)

/-- Absolute coefficient sum of the fixed polynomial. -/
def total (p : MvPolynomial σ k) : ℝ := ∑ d ∈ p.support, v (p.coeff d)

theorem total_nonneg (p : MvPolynomial σ k) : 0 ≤ total v p :=
  sum_nonneg fun _ _ => v.nonneg _

theorem mass_aeval (hr : 0 ≤ r) {n : ℕ} {y : σ → MvPowerSeries J k}
    (hy : ∀ j, mass v r n (y j) ≤ 1) (p : MvPolynomial σ k) :
    mass v r n (MvPolynomial.aeval y p) ≤ total v p := by
  change mass v r n (MvPolynomial.eval₂ C y p) ≤ _
  rw [MvPolynomial.eval₂_eq]
  refine le_trans (mass_sum v hr _ _ _) (sum_le_sum fun d _ => ?_)
  rw [← MvPowerSeries.smul_eq_C_mul, mass_smul]
  exact mul_le_of_le_one_right (v.nonneg _)
    (unit_prod v hr _ _ fun i => unit_pow v hr (hy i) _)

end
end SectionConjecture.LogBound.InverseChart
