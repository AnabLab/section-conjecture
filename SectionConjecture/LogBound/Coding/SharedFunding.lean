import SectionConjecture.LogBound.Coding.SharedResponse

/-!
# Funding the shared terms without the moving denominator

Pocode 148–193. Take the shared degree and log size at most k^τ₁,
using the slack over the k^(τ₁/2) inputs. After multiplication by
the fixed selector and normalization the binary price fits under
twice k^(5 a₊). The auxiliary number of bits has exponent 16 a₊.
-/

namespace SectionConjecture.LogBound.Coding.code

noncomputable section

open Real Filter Scales PriceBounds MvPolynomial OAI.Algebra
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (B : Band) (r R n : ℕ) {k : ℝ}

theorem shared_pitch :
    B.τ₁ ≤ 5 * B.upper ∧ 5 * B.upper < 4 * pitch false B.upper ∧
    4 * pitch false B.upper < 4 * spanPower false B.upper := by
  simp only [Band.τ₁, Band.lower, pitch, spanPower, Bool.false_eq_true, ↓reduceIte]
  constructor
  · linarith [upper_pos B]
  constructor <;> linarith [upper_pos B]

theorem shared_room :
    ∀ᶠ k : ℝ in atTop,
      let g := code B false r R k
      ∀ w : ℕ, (w : ℝ) ≤ k ^ B.τ₁ →
        ((w + (selectorPolynomial R).totalDegree + 2 * g.N + 1 : ℕ) : ℝ) ≤
          g.k ^ spanPower false g.a := by
  obtain ⟨h₀, h₁, h₂⟩ := shared_pitch B
  let d := (selectorPolynomial R).totalDegree
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (sub_pos.mpr h₂)).eventually_ge_atTop ((d : ℝ) + 6)] with k hk h
  intro g w hw
  have hk0 := zero_lt_one.trans_le hk
  have h1 : 1 ≤ k ^ (4 * pitch false B.upper) :=
    one_le_rpow hk (by linarith [upper_pos B])
  have hh := hw.trans (rpow_le_rpow_of_exponent_le hk (h₀.trans h₁.le))
  have hbig := mul_le_mul_of_nonneg_right h (zero_le_one.trans h1)
  rw [← rpow_add hk0, sub_add_cancel] at hbig
  change _ ≤ (code B false r R k).k ^ spanPower false B.upper
  rw [scale B false r R hk0.le]
  push_cast
  dsimp only [g]
  have hd := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) h1
  dsimp only [d] at hd hbig
  linarith only [hh, hbig, hd, h1, bits_le B false r R hk]

/-- The fixed cost of a shared seed, exclusive of the payload. -/
def sharedFactor (r R : ℕ) : ℝ :=
  ((R.factorial / (r - 1).factorial : ℕ) : ℝ) * ‖selectorPolynomial R‖ *
    (1 + R * (1 + (1 : ℝ)) ^ R)

theorem shared_price :
    ∀ᶠ k : ℝ in atTop, ∀ f : MvPolynomial (Key n) ℚ, ‖f‖ ≤ exp (k ^ B.τ₁) →
      (code B false r R k).price 1 f ≤ exp (2 * k ^ (5 * B.upper)) := by
  have hu := upper_pos B
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by positivity : 0 < 5 * B.upper)).eventually_ge_atTop
      (log (1 + sharedFactor r R))] with k hk h
  intro f hf
  have h0 : 0 ≤ sharedFactor r R := by unfold sharedFactor; positivity
  have he := (log_le_iff_le_exp (by positivity)).mp h
  have hF := (le_add_of_nonneg_left zero_le_one).trans he
  have hp := hf.trans (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hk (shared_pitch B).1))
  rw [two_mul, exp_add]
  refine le_trans ?_ (mul_le_mul hF hp (norm_nonneg _) (exp_pos _).le)
  simp only [price, tune, code, divisor, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, one_mul,
    sharedFactor, mul_assoc, le_refl]

/-- The binary degree per unit ramp is bounded by the ordinary price
at the very same k, including all the corrections. -/
theorem shared_binary :
    ∀ᶠ k : ℝ in atTop, ∀ A : ℝ, A ≤ k ^ (5 * B.upper) →
      2 * (max (2 * k ^ (5 * B.upper)) A / log 2 + 1) ≤ ordinary B k := by
  have hu := upper_pos B
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop hu).eventually_ge_atTop (2 * (2 / log 2 + 1))] with k hk h
  intro A hA
  have h1 := one_le_rpow hk (by positivity : 0 ≤ 5 * B.upper)
  have hh := mul_le_mul_of_nonneg_right h (zero_le_one.trans h1)
  rw [← rpow_add (zero_lt_one.trans_le hk),
    show B.upper + 5 * B.upper = 6 * B.upper by ring] at hh
  rw [max_eq_left (show A ≤ 2 * k ^ (5 * B.upper) by linarith)]
  refine le_trans ?_ hh
  rw [mul_assoc 2 (_ + 1), add_mul, one_mul, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by norm_num)

end
end SectionConjecture.LogBound.Coding.code
