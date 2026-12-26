import SectionConjecture.LogBound.InverseChart.Mass
import SectionConjecture.LogBound.InverseChart.Paired

/-!
# Truncated estimates for products of centred series

Trperiod 779–795. Count each pair of multi-indices once in the
Cauchy product. With two centred factors every nonzero summand
uses degrees strictly below the output degree.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open Finset MvPowerSeries

variable {k J : Type} [Field k] [Finite J] (v : AbsoluteValue k ℝ) {r : ℝ}
  {n m l : ℕ} {f g : MvPowerSeries J k}


private theorem product_bound (hr : 0 ≤ r)
    (h : ∀ a b : J →₀ ℕ, a.degree + b.degree ≤ n → coeff a f ≠ 0 → coeff b g ≠ 0 →
      a.degree ≤ m ∧ b.degree ≤ l) :
    mass v r n (f * g) ≤ mass v r m f * mass v r l g := by
  classical
  let w (z : MvPowerSeries J k) (d : J →₀ ℕ) := v (coeff d z) * r ^ d.degree
  have hw (z d) : 0 ≤ w z d := mul_nonneg (v.nonneg _) (by positivity)
  have hh (i j : J →₀ ℕ) (hij : i + j ∈ indices J n) (hi : w f i ≠ 0) (hj : w g j ≠ 0) :
      i ∈ indices J m ∧ j ∈ indices J l := by
    simp only [mem_indices, map_add] at hij ⊢
    exact h i j hij (fun hf => hi (by simp [w, hf])) (fun hg => hj (by simp [w, hg]))
  unfold mass
  refine le_trans (sum_le_sum ?_) (paired (w f) (w g) (hw _) (hw _) hh)
  intro d hd
  rw [coeff_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (v.sum_le ..) (by positivity)) ?_
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun e he => ?_)
  rw [map_mul, ← mem_antidiagonal.mp he, map_add, pow_add, mul_mul_mul_comm]

theorem mass_mul (hr : 0 ≤ r) (n : ℕ) (f g : MvPowerSeries J k) :
    mass v r n (f * g) ≤ mass v r n f * mass v r n g :=
  product_bound v hr (by intro a b h _ _; omega)

omit [Finite J] in
private theorem positive_degree {a : J →₀ ℕ} (h : coeff a f ≠ 0) (hf : constantCoeff f = 0) :
    0 < a.degree := by
  by_contra! he
  rw [(Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero he),
    coeff_zero_eq_constantCoeff, hf] at h
  contradiction

theorem mass_step (hr : 0 ≤ r) (n : ℕ) (p : MvPowerSeries J k)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    mass v r (n+1) (p * (f * g)) ≤ mass v r n p * (mass v r n f * mass v r n g) := by
  have hfg : constantCoeff (f * g) = 0 := by simp [hf]
  refine le_trans (b := mass v r n p * mass v r (n+1) (f * g)) (product_bound v hr ?_)
    (mul_le_mul_of_nonneg_left (product_bound v hr ?_) (mass_nonneg v hr n p))
  · intro a b h ha hb
    have := positive_degree hb hfg
    omega
  · intro a b h ha hb
    have := positive_degree ha hf
    have := positive_degree hb hg
    omega

end SectionConjecture.LogBound.InverseChart
