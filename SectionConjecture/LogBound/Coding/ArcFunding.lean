import SectionConjecture.LogBound.Coding.BandFunding
import SectionConjecture.LogBound.Coding.SecondChange
import SectionConjecture.LogBound.PriceBounds.Rates

/-!
# The two extra changes at the arc price

Pocode 121–188 and Proof-UniversalPrices §3. The time degree, the
logarithm of the denominator and the log size of the cleared
numerator can grow as k^(1 − a₋/2). A single constant works for
all polynomials and denominators within these bounds at all
sufficiently large levels.
-/

namespace SectionConjecture.LogBound.Coding.code

noncomputable section

open Real Filter Scales PriceBounds MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (B : Band) (r R n : ℕ) (c : ℝ) {k : ℝ}

theorem arc_pitch :
    5 * B.upper ≤ 1 - B.lower / 2 ∧ 1 - B.lower / 2 < 4 * pitch true B.upper ∧
    4 * pitch true B.upper < 4 * spanPower true B.upper := by
  simp only [Band.lower, pitch, spanPower, ↓reduceIte]
  constructor
  · linarith [upper_le B]
  constructor <;> linarith [upper_le B, upper_pos B]

theorem ramp_one (hk : 1 ≤ k) : 1 ≤ ramp B k :=
  one_le_rpow hk (by linarith [(arc_pitch B).1, upper_pos B])

/-- Leave space above the entire input degree for two bit allowances. -/
theorem arc_room (hc : 0 ≤ c) :
    ∀ᶠ k : ℝ in atTop,
      let g := code B true r R k
      ∀ w : ℕ, (w : ℝ) ≤ c * ramp B k →
        ((w + 2 * g.N + 1 : ℕ) : ℝ) ≤ g.k ^ spanPower true g.a := by
  obtain ⟨_, h₁, h₂⟩ := arc_pitch B
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (sub_pos.mpr h₂)).eventually_ge_atTop (c + 5)] with k hk h
  intro g w hw
  have hk0 := zero_lt_one.trans_le hk
  have he : ramp B k ≤ k ^ (4 * pitch true B.upper) :=
    rpow_le_rpow_of_exponent_le hk h₁.le
  have h1 := (ramp_one B hk).trans he
  have hbig := mul_le_mul_of_nonneg_right h (zero_le_one.trans h1)
  rw [← rpow_add hk0, sub_add_cancel] at hbig
  change _ ≤ (code B true r R k).k ^ spanPower true B.upper
  rw [scale B true r R hk0.le]
  push_cast
  dsimp only [g]
  linarith only [h1, bits_le B true r R hk, hw.trans (mul_le_mul_of_nonneg_left he hc), hbig]

/-- Thresholds for the constant factorial and solvent powers. -/
theorem fixed_room (e : Bool) :
    ∀ᶠ k : ℝ in atTop,
      let g := code B e r R k
      g.R ≤ g.k ^ (20 * g.a) ∧ (g.R : ℝ) + 1 ≤ g.k ^ (g.a / 8) := by
  have hu := upper_pos B
  filter_upwards [eventually_ge_atTop 0,
    (tendsto_rpow_atTop (by positivity : 0 < 4 * (20 * B.upper))).eventually_ge_atTop R,
    (tendsto_rpow_atTop (by positivity : 0 < 4 * (B.upper / 8))).eventually_ge_atTop
      ((R : ℝ) + 1)] with k hk h₁ h₂
  change R ≤ (code B e r R k).k ^ (20 * B.upper) ∧
    (R : ℝ) + 1 ≤ (code B e r R k).k ^ (B.upper / 8)
  rwa [scale B e r R hk, scale B e r R hk, and_iff_right h₁]

/-- Uniform constant for the price of either moving switch. -/
def arcFactor (R : ℕ) (c : ℝ) : ℝ :=
  1 + log (1 + (R.factorial : ℝ)) + log (1 + R) + R * log 2 + (R + 2) * c

theorem arcFactor_one (hc : 0 ≤ c) : 1 ≤ arcFactor R c := by
  have h := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hf := log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) R.factorial) :
    (1 : ℝ) ≤ 1 + R.factorial)
  have hr := log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) R) : (1 : ℝ) ≤ 1 + R)
  unfold arcFactor
  linarith only [hf, hr, mul_nonneg (Nat.cast_nonneg (α := ℝ) R) h,
    mul_nonneg (by positivity : (0 : ℝ) ≤ R + 2) hc]

theorem arc_price (hk : 1 ≤ k) {s : MvPolynomial (Motion n) ℤ} {D : ℕ} {L : ℝ}
    (hs : log (1 + ‖s‖) ≤ c * ramp B k) (hD : log D ≤ c * ramp B k) (hL : L ≤ c * ramp B k) :
    motionPrice (code B true r R k) s D L ≤ arcFactor R c * ramp B k := by
  have ht : ((code B true r R k).tune : ℝ) ≤ R.factorial :=
    Nat.cast_le.mpr (Nat.div_le_self ..)
  have hp := log_le_log (by positivity) (add_le_add (le_refl (1 : ℝ)) ht)
  have hcost : 0 ≤ arcFactor R c - (R + 2) * c := by
    have h := arcFactor_one R 0 le_rfl
    unfold arcFactor at *
    linarith
  have hh := mul_le_mul_of_nonneg_left (ramp_one B hk) hcost
  unfold motionPrice arcFactor at *
  change _ + log (1 + (R : ℝ)) + R * _ + _ + _ ≤ _
  linarith only [hh, hp, hs, hL, mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) R)]

end
end SectionConjecture.LogBound.Coding.code
