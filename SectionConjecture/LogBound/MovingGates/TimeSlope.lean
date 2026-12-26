import SectionConjecture.LogBound.MovingGates.DisplacementPrice
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Time slope of an arc obtained by radial integration

In trperiod 782–846 and 935–948, the denominator introduced by integrating a
form in degree `j` is `j`. Substitution of a series with zero constant term
can only increase this degree. Charge the resulting lcm in degree `m` against
one slope on the whole arc through degree `n`. At the specified prime we
instead use the initial scaling of the parameter.
-/

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open Arith PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real Finset
open CompositeHeights (Airy)

namespace Radial

/-- The local charge of each division spread across its earliest possible degree. -/
def loss (n : ℕ) (v : Emb qbar) : ℝ :=
  ∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ * levy v j

/-- Weighted over all embeddings, the losses cost at most the harmonic sum times log n. -/
theorem loss_budget (n : ℕ) : Emb.Budget (loss n) (log n * (1 + log n)) := by
  have h : Emb.Budget (loss n) (∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ * log j) :=
    .sum (fun j hj => (budget_levy (show 0 < j from (mem_Icc.mp hj).1)).mul
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
  refine h.mono (le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n)
    (log_natCast_nonneg n)))
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from (mem_Icc.mp hj).1)
  rw [Rat.cast_inv, Rat.cast_natCast, mul_comm (log _)]
  exact mul_le_mul_of_nonneg_left (log_le_log hpos (by exact_mod_cast (mem_Icc.mp hj).2))
    (by positivity)

/-- The integration charge vanishes at infinity. -/
theorem loss_arch (n : ℕ) {v : Emb qbar} (hv : v.base = none) : loss n v = 0 :=
  Finset.sum_eq_zero fun _ hj => by rw [levy_arch (mem_Icc.mp hj).1 hv, mul_zero]

private theorem levy_factorial (v : Emb qbar) (m : ℕ) :
    levy v m.factorial = ∑ j ∈ Icc 1 m, levy v j := by
  induction m with
  | zero =>
    simp [levy, fee]
  | succ m ih =>
    rw [Nat.factorial_succ, levy_mul v (Nat.succ_pos m) (Nat.factorial_pos m), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), add_comm]

private theorem levy_dvd {v : Emb qbar} {d e : ℕ} (hd : 0 < d) (he : 0 < e) (h : d ∣ e) :
    levy v d ≤ levy v e := by
  obtain ⟨r, rfl⟩ := h
  rw [levy_mul v hd (Nat.pos_of_mul_pos_left he)]
  exact le_add_of_nonneg_right (levy_nn ..)

/-- Degree `m` pays for the denominator of the entire jet through that degree. -/
theorem levy_lcm_le {m n : ℕ} (hmn : m ≤ n) (v : Emb qbar) :
    levy v (Nat.lcmUpto m) ≤ loss n v * m := by
  calc
    _ ≤ levy v m.factorial := levy_dvd (Nat.lcmUpto_pos m) (Nat.factorial_pos m)
      (Nat.lcmUpto_dvd_factorial m)
    _ ≤ loss m v * m := by
      rw [levy_factorial, loss, sum_mul]
      refine sum_le_sum fun j hj => ?_
      have hpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from (mem_Icc.mp hj).1)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hj).2
      exact le_trans (by field_simp; exact le_rfl : levy v j ≤ (j : ℝ)⁻¹ * levy v j * j)
        (mul_le_mul_of_nonneg_left hjm (mul_nonneg (by positivity) (levy_nn ..)))
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hmn)
        (fun _ _ _ => mul_nonneg (by positivity) (levy_nn ..))) (Nat.cast_nonneg m)

/-- Every embedding over p gives the same absolute value on natural numbers. -/
theorem abv_nat {v : Emb qbar} {p : Nat.Primes} (hv : v.base = some p)
    {d : ℕ} (hd : 0 < d) :
    v.abv d = ((p.val : ℝ) ^ d.factorization p.val)⁻¹ := by
  let : Fact p.val.Prime := ⟨p.property⟩
  rw [← Emb.norm_cHom, map_natCast, hv]
  change ‖(d : ℂ_[p.val])‖ = _
  rw [← map_natCast (algebraMap ℚ_[p.val] ℂ_[p.val]), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hd.ne'), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, Nat.factorization_def _ p.property]

/-- At any one finite place the lcm loss is at most `log m`. -/
theorem levy_lcm_local {v : Emb qbar} {p : Nat.Primes} (hv : v.base = some p)
    {m : ℕ} (hm : 0 < m) : levy v (Nat.lcmUpto m) ≤ log m := by
  have hp := p.property.pos
  rw [levy_fin (Nat.lcmUpto_pos m) (by simp [hv] : v.base ≠ none), abv_nat hv
    (Nat.lcmUpto_pos m), Nat.factorization_lcmUpto m p.property, log_inv, neg_neg]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p.val hm.ne')

variable (p : Nat.Primes) (c : ℕ) (a : ℕ → ℕ → qbar)

/-- In time degree `m`, group the terms after integral digit substitution
by their degree `j` in the scaled, univariate or multivariate parameter.
The group coordinates use the same expression by including a factor `j`
in the numerator. The extra scaling is `p^(c+1)`. -/
def coeff (m : ℕ) : qbar :=
  ∑ j ∈ Icc 1 m, a m j * (p.val : qbar) ^ ((c + 1) * j) / j

/-- The constant term has been subtracted before the substitution. -/
@[simp] theorem coeff_zero : coeff p c a 0 = 0 := by simp [coeff]

variable {v : Emb qbar} {m n : ℕ}

private theorem sum_fin (hv : v.base ≠ none) {b : ℝ}
    (h : ∀ j ∈ Icc 1 m, v.abv (a m j * (p.val : qbar) ^ ((c + 1) * j) / j) ≤ exp b) :
    v.abv (coeff p c a m) ≤ exp b := by
  simpa only [coeff, Emb.arch, ite_eq_right hv, zero_add] using v.abv_sum_le h

/-- At the selected prime the initial scaling pays for the integration
even if the first digit contributes to arbitrarily late time degrees. -/
theorem coeff_selected (hv : v.base = some p)
    (ha : ∀ j ∈ Icc 1 m, v.abv (a m j) ≤ 1) :
    v.abv (coeff p c a m) ≤ exp (-(c * log p.val)) := by
  refine sum_fin p c a (by simp [hv]) fun j hj => ?_
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have hp := p.property.pos
  have hle : c + j.factorization p.val ≤ (c + 1) * j := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hj') (Nat.factorization_lt _ hj'.ne').le
  have hpow : v.abv (p.val : qbar) ≤ exp (-log p.val) := by
    rw [abv_nat hv hp, Nat.Prime.factorization_self p.property, pow_one, exp_neg,
      exp_log (by positivity)]
  refine (v.abv_div_le (v.abv_mul_le (show v.abv (a m j) ≤ exp 0 by
    simpa using ha j hj) (v.abv_pow_le hpow ((c + 1) * j))) j).trans (exp_le_exp.mpr ?_)
  rw [abv_nat hv hj', log_inv, log_pow]
  have hreal : (c : ℝ) + j.factorization p.val ≤ ((c + 1) * j : ℕ) := by exact_mod_cast hle
  linarith only [mul_le_mul_of_nonneg_right hreal (log_natCast_nonneg p.val)]

/-- The bound on the unscaled numerators at a finite place suffices for
one common slope, independent of the number of terms in each degree. -/
theorem coeff_finite (hv : v.base ≠ none) (hm : m ≤ n)
    (ha : ∀ j ∈ Icc 1 m, v.abv (a m j) ≤ 1) :
    v.abv (coeff p c a m) ≤ exp (loss n v * m) := by
  refine sum_fin p c a hv fun j hj => ?_
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have hp : v.abv (p.val : qbar) ≤ 1 :=
    (v.isNonarchimedean hv).apply_natCast_le_one (by simp) (by simp)
  have hnum : v.abv (a m j * p.val ^ ((c + 1) * j) : qbar) ≤ exp 0 := by
    rw [map_mul, map_pow, exp_zero]
    exact (mul_le_of_le_one_left (pow_nonneg (v.abv.nonneg _) _) (ha j hj)).trans
      (pow_le_one₀ (v.abv.nonneg _) hp)
  refine (v.abv_div_le hnum j).trans (exp_le_exp.mpr ?_)
  rw [zero_sub, ← levy_fin hj' hv]
  exact (levy_dvd hj' (Nat.lcmUpto_pos m) (Finset.dvd_lcm (f := id) hj)).trans
    (levy_lcm_le hm v)

/-- The complex cost of scaling and summing over the radial degrees. -/
def archRate (H : ℝ) : ℝ := H + (c + 1) * log p.val + 1

/-- The complex estimates need no lcm factors. -/
theorem coeff_arch (hv : v.base = none) {H : ℝ}
    (ha : ∀ j ∈ Icc 1 m, v.abv (a m j) ≤ exp (H * m)) :
    v.abv (coeff p c a m) ≤ exp (archRate p c H * m) := by
  have hp := p.property.pos
  have hcard : ((Icc 1 m).card : ℝ) ≤ exp m := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    linarith [Real.add_one_le_exp m]
  have h : v.abv (coeff p c a m) ≤
      exp (v.arch m + ((H + (c + 1) * log p.val) * m)) := by
    refine v.abv_sum_le_of_card hcard fun j hj => ?_
    have hpow : v.abv (p.val : qbar) ≤ exp (log p.val) := by
      rw [abv_count hv, exp_log (by positivity)]
    refine (v.abv_div_le (v.abv_mul_le (ha j hj) (v.abv_pow_le hpow ((c + 1) * j))) j).trans
      (exp_le_exp.mpr ?_)
    rw [abv_count hv]
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hj).2
    push_cast
    linarith only [log_natCast_nonneg j, mul_le_mul_of_nonneg_left hjm
      (mul_nonneg (by positivity : (0 : ℝ) ≤ c + 1) (log_natCast_nonneg p.val))]
  refine h.trans (exp_le_exp.mpr ?_)
  rw [Emb.arch, ite_eq_left hv, archRate]
  exact le_of_eq (by ring)

end Radial
end
end SectionConjecture.LogBound.MovingGates
