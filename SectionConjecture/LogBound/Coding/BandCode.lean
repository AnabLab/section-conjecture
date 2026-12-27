import SectionConjecture.LogBound.Coding.BitPrice
import SectionConjecture.LogBound.Scales.Range

/-!
# Choosing the finite encoder at the band cutoff

Pocode 148–188 and Proof-UniversalPrices §3. Use k⁴ for the auxiliary
scale of the finite polynomial identity, so the ramp cutoff is
exactly ⌈k^(4 a₊)⌉. We only use the generous internal bit bound for
existence. The actual binary degrees come from `encode_price`.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open Real OAI.Algebra Scales
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters

/-- The shared and extra changes use one cutoff and two bit allowances. -/
def code (B : Band) (e : Bool) (r R : ℕ) (k : ℝ) : EncodingParameters :=
  ⟨k ^ 4, B.upper, e, r, R⟩

namespace code

variable (B : Band) (e : Bool) (r R : ℕ) {k : ℝ}

theorem upper_pos : 0 < B.upper := by
  unfold Band.upper
  exact div_pos B.gamma.1 (by norm_num)

theorem upper_le : B.upper ≤ 1 / 1600 :=
  div_le_div_of_nonneg_right B.gamma.2.le (by norm_num)

theorem mild (hk : 1 ≤ k) : Mild (code B e r R k).k (code B e r R k).a :=
  ⟨one_le_pow₀ hk, (upper_pos B).le, (upper_le B).trans (by norm_num)⟩

theorem scale (hk : 0 ≤ k) (a : ℝ) :
    (code B e r R k).k ^ a = k ^ (4 * a) := by
  rw [code, rpow_mul hk, rpow_ofNat]

/-- This is the actual cutoff K₀ of the finite prescription. -/
theorem cutoff_eq (hk : 0 ≤ k) :
    (code B e r R k).K = ⌈k ^ (4 * B.upper)⌉₊ :=
  congrArg Nat.ceil (scale B e r R hk B.upper)

theorem pitch_range : 4 * B.upper ≤ pitch e B.upper ∧ pitch e B.upper ≤ 1 := by
  cases e <;> simp only [pitch, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [upper_pos B, upper_le B]

theorem bits_eq (hk : 0 ≤ k) :
    (code B e r R k).N = ⌈k ^ (4 * pitch e B.upper)⌉₊ :=
  congrArg Nat.ceil (scale B e r R hk (pitch e B.upper))

theorem cutoff_le (hk : 1 ≤ k) :
    ((code B e r R k).K : ℝ) ≤ 2 * k ^ (4 * B.upper) := by
  have h := one_le_rpow hk (by linarith [upper_pos B] : 0 ≤ 4 * B.upper)
  rw [cutoff_eq B e r R (zero_le_one.trans hk)]
  linarith only [h, Nat.ceil_lt_add_one (zero_le_one.trans h)]

theorem bits_le (hk : 1 ≤ k) :
    ((code B e r R k).N : ℝ) ≤ 2 * k ^ (4 * pitch e B.upper) := by
  have h := one_le_rpow hk (by linarith [upper_pos B, (pitch_range B e).1] :
    0 ≤ 4 * pitch e B.upper)
  rw [bits_eq B e r R (zero_le_one.trans hk)]
  linarith only [h, Nat.ceil_lt_add_one (zero_le_one.trans h)]

private theorem bit_sizes (hk : 2 ≤ k) :
    ((code B e r R k).K : ℝ) ≤ k ^ 5 ∧ ((code B e r R k).N : ℝ) ≤ k ^ 5 := by
  have hk1 : 1 ≤ k := by linarith
  have h (y : ℝ) (hy : y ≤ 1) : 2 * k ^ (4 * y) ≤ k ^ 5 := by
    rw [pow_succ, mul_comm]
    apply mul_le_mul _ hk (by norm_num) (by positivity)
    simpa using rpow_le_rpow_of_exponent_le hk1 (show 4 * y ≤ 4 by linarith)
  exact ⟨(cutoff_le B e r R hk1).trans (h _ (by linarith [upper_le B])),
    (bits_le B e r R hk1).trans (h _ (pitch_range B e).2)⟩

theorem log_cutoff_le (hk : 2 ≤ k) : log (code B e r R k).K ≤ 5 * log k := by
  have h := cutoff_pos (mild B e r R (by linarith : 1 ≤ k))
  simpa using log_le_log (by positivity) (bit_sizes B e r R hk).1

private theorem plus_one {z : ℝ} (hk : 2 ≤ k) (m : ℕ) (hz : z ≤ k ^ m) :
    z + 1 ≤ k ^ (m + 1) := by
  have h := one_le_pow₀ (n := m) (show 1 ≤ k by linarith)
  rw [pow_succ]
  nlinarith only [hz, h, mul_le_mul_of_nonneg_left hk (zero_le_one.trans h)]

/-- A coarse polynomial exponent for the support count and one encoding. -/
def feeDegree (n R : ℕ) := 10 * Fintype.card (ThetaLimit n) + (5 + (1 + (R + 6 * R)))

theorem fee_le (n : ℕ) (hk : 3 ≤ k) (hR : (R : ℝ) ≤ k) :
    (code B e r R k).fee n ≤ k ^ feeDegree n R := by
  have hk2 : 2 ≤ k := by linarith
  have hk0 : 0 ≤ k := by linarith
  obtain ⟨hK, hN⟩ := bit_sizes B e r R hk2
  have hw : width (k ^ 4) B.upper ≤ k ^ 9 := by
    rw [show 9 = 4 + 5 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  unfold feeDegree
  rw [pow_add, pow_mul, pow_add, pow_add, pow_add, pow_mul, pow_one]
  refine mul_le_mul ?_ ?_ (integerEncodingNormBound_nonneg ..) (by positivity)
  · exact pow_le_pow_left₀ (add_nonneg (width_nonneg (by positivity) _) zero_le_one)
      (plus_one hk2 9 hw) _
  · unfold integerEncodingNormBound
    apply mul_le_mul hN _ (by positivity) (by positivity)
    apply mul_le_mul hR _ (by positivity) hk0
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hk R)
      (pow_le_pow_left₀ (by positivity) (plus_one hk2 5 hN) R) (by positivity) (by positivity)

/-- The norm of the whole finite response has a polynomial budget. -/
theorem bill_le (n : ℕ) (hk : 3 ≤ k) (hR : (R : ℝ) ≤ k) :
    (code B e r R k).bill n ≤ k ^ (5 + feeDegree n R) := by
  have h2 : 2 ≤ k := by linarith
  have h0 : 0 ≤ k := by linarith
  rw [pow_add]
  exact mul_le_mul (bit_sizes B e r R h2).1 (fee_le B e r R n hk hR)
    (mul_nonneg (room_nonneg n (mild B e r R (by linarith : 1 ≤ k)).nonneg _)
      (integerEncodingNormBound_nonneg ..)) (by positivity)

theorem log_fee_le (n : ℕ) (hk : 3 ≤ k) (hR : (R : ℝ) ≤ k) :
    log (1 + (code B e r R k).fee n) ≤ ((feeDegree n R : ℝ) + 1) * log k := by
  have h0 : 0 ≤ (code B e r R k).fee n := mul_nonneg
    (room_nonneg n (mild B e r R (by linarith : 1 ≤ k)).nonneg _)
    (integerEncodingNormBound_nonneg ..)
  rw [add_comm 1, ← Nat.cast_succ, ← log_pow]
  exact log_le_log (by positivity) (plus_one (by linarith) _ (fee_le B e r R n hk hR))

end code
end
end SectionConjecture.LogBound.Coding
