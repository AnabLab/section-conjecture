import SectionConjecture.LogBound.SharedRamp.Values
import SectionConjecture.LogBound.Coding.RampPrice

/-!
# Weighted heights of the ordinary ramp coordinates

Pocode 148–193 and Proof-UniversalPrices §3. The factorial contributes
with weight R, and the potentially larger denominator has weight zero.
The estimate precedes the choice of field, markings and denominator.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

open Filter Real Scales PriceBounds PhysicalRatios
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets VolumeComparison Arith

private theorem nat_height (K : Type) [Field K] [NumberField K] (m : ℕ)
    (hm : 1 ≤ (m : ℝ)) : Arith.height (m : K) = log m := by
  rw [← Int.cast_natCast, height_intCast, Int.norm_natCast, max_eq_right hm]

/-- The factor R is kept on the left, including at order zero. -/
private theorem weighted_factorial (B : Band) (R : ℕ) :
    ∀ᶠ k : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K],
      (R : ℝ) * Arith.height ((code B true R R k).H : K) ≤ ordinary B k := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), code.factorial_price B true R R] with k hk price
  intro K _ _
  let g := code B true R R k
  have hH : 0 < g.H := pow_pos (Nat.factorial_pos _) _
  have hh : 1 ≤ (g.H : ℝ) := by exact_mod_cast hH
  have hf : 1 ≤ (R.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos R
  have hpow : (g.H : ℝ) ^ R ≤ exp (k ^ (5 * B.upper)) := by
    refine le_trans ?_ price
    exact (pow_le_pow_left₀ (Nat.cast_nonneg g.H) (le_add_of_nonneg_left zero_le_one) R).trans
      (le_mul_of_one_le_left (by positivity) hf)
  rw [nat_height K g.H hh, ← log_pow]
  refine ((log_le_iff_le_exp (by positivity)).mpr hpow).trans ?_
  unfold ordinary
  exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hk)
    (by linarith only [code.upper_pos B])

/-- A bound for every summand of the stationary cost in
`ordinaryBudget_slopes`, at both time markings. -/
theorem ramp_weights (V : FI) (B : Band) (R : ℕ) :
    ∀ᶠ k : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K]
      (M : ℝ) (_hM : 1 ≤ M) (β θ : K) (y : V.α → K),
      Arith.height β ≤ k ^ B.τ₁ * M →
      Arith.height θ ≤ k ^ B.τ₁ * M →
      (∀ i, Arith.height (y i) ≤ k ^ B.τ₁ * M) →
      ∀ (D : ℕ) (arc : Bool) (i : output V),
        PhysicalRatios.common V B k R i *
            (2 * Arith.height (rampValues β θ D (code B true R R k) arc y i) + 1) ≤
          (4 + R : ℝ) * (k ^ (2 * B.τ₁) * M + ordinary B k) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), weighted_factorial B R] with k hk fact
  intro K _ _ M hM β θ y hb ht hy D arc i
  have hu := code.upper_pos B
  have hp : 1 ≤ k ^ B.τ₁ := one_le_rpow hk (by unfold Band.τ₁ Band.lower; positivity)
  have ho := ordinary_one B hk
  have hq : 1 ≤ k ^ B.τ₁ * M := one_le_mul_of_one_le_of_one_le hp hM
  have hs : k ^ (2 * B.τ₁) = k ^ B.τ₁ * k ^ B.τ₁ := by
    rw [two_mul, Real.rpow_add (lt_of_lt_of_le zero_lt_one hk)]
  let total := (4 + R : ℝ) * (k ^ (2 * B.τ₁) * M + ordinary B k)
  have coeff : (3 : ℝ) ≤ 4 + R := by linarith only [Nat.cast_nonneg (α := ℝ) R]
  have fixed : (4 + R : ℝ) * ordinary B k ≤ total :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have three : 3 * ordinary B k ≤ total :=
    (mul_le_mul_of_nonneg_right coeff (zero_le_one.trans ho)).trans fixed
  have point (z : K) (hz : Arith.height z ≤ k ^ B.τ₁ * M) :
      k ^ B.τ₁ * (2 * Arith.height z + 1) ≤ total := by
    have sub : 3 * (k ^ (2 * B.τ₁) * M) ≤ total :=
      mul_le_mul coeff
        (le_add_of_nonneg_right (zero_le_one.trans ho)) (by positivity) (by positivity)
    refine le_trans ?_ sub
    rw [hs, mul_assoc, mul_left_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hz, hq]) (zero_le_one.trans hp)
  have binary : ordinary B k * (2 * Arith.height (2 : K) + 1) ≤ total := by
    have h₂ := nat_height K 2 (by norm_num)
    norm_num at h₂
    rw [h₂, mul_comm]
    refine (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans ho)).trans three
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have empty : (0 : ℝ) ≤ total := (by linarith only [ho] : 0 ≤ 3 * ordinary B k).trans three
  rcases i with (i | i) | i
  · exact point (y i) (hy i)
  · exact point β hb
  fin_cases i
  · apply point (if arc then 1 else θ)
    split
    · rw [height_one]
      exact zero_le_one.trans hq
    · exact ht
  · exact binary
  · change (1 : ℝ) * (2 * Arith.height (1 : K) + 1) ≤ total
    rw [height_one]
    linarith only [ho, three]
  · exact (zero_mul (2 * Arith.height ((D : K)⁻¹) + 1)).le.trans empty
  · exact (zero_mul (2 * Arith.height (2 : K) + 1)).le.trans empty
  · change (R : ℝ) * (2 * Arith.height ((code B true R R k).H : K) + 1) ≤ total
    refine le_trans ?_ fixed
    linarith only [fact K, ho, mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg (α := ℝ) R)]

end SectionConjecture.LogBound.Coding.SmallColumns.Table
