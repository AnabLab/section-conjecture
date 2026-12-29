import SectionConjecture.LogBound.Coding.BandCode

/-!
# Paying for the corrections at the physical cutoff

Pocode 148–188 and Proof-UniversalPrices §3. The cost of one
correction has logarithm at most k^(5 a₊) eventually. This also
pays for the factorial power. The available number of bits has
a strictly larger exponent even for the shared code.
-/

namespace SectionConjecture.LogBound.Coding.code

noncomputable section

open Real Filter Scales
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters

variable (B : Band) (e : Bool) (r R n : ℕ) {k : ℝ}

/-- A uniform coefficient in the bound by k^(4 a₊) log k. -/
def overhead (n R : ℕ) : ℝ :=
  (feeDegree n R : ℝ) + 7 + R + 10 * (R + 1) * R

theorem correction_bound (hk : 3 ≤ k) (hr : 0 < R) (hR : (R : ℝ) ≤ k) :
    correction (code B e r R k) n ≤ overhead n R * log k * k ^ (4 * B.upper) := by
  have hk1 : 1 ≤ k := by linarith
  have h2 : 2 ≤ k := by linarith
  have hl := log_nonneg hk1
  have hu := upper_pos B
  have ha := one_le_rpow hk1 (by positivity : 0 ≤ 4 * B.upper)
  have hK := log_cutoff_le B e r R h2
  have hsmall : log (1 + (code B e r R k).fee n) + log (code B e r R k).K + log R +
      R * log 2 ≤ ((feeDegree n R : ℝ) + 7 + R) * log k := by
    linarith only [log_fee_le B e r R n hk hR, hK, log_le_log (by positivity) hR,
      mul_le_mul_of_nonneg_left (log_le_log (by norm_num) h2) (Nat.cast_nonneg (α := ℝ) R)]
  have hlarge := mul_le_mul_of_nonneg_left
    (mul_le_mul (cutoff_le B e r R hk1) hK (log_natCast_nonneg _) (by positivity))
    (by positivity : 0 ≤ ((R : ℝ) + 1) * R)
  have hc := mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ ((feeDegree n R : ℝ) + 7 + R) * log k)
  unfold correction overhead
  change _ + _ + log R + R * log 2 + ((R : ℝ) + 1) * R * _ * _ ≤ _
  linarith only [hsmall, hlarge, hc]

theorem log_margin (C : ℝ) :
    ∀ᶠ k : ℝ in atTop, C * log k * k ^ (4 * B.upper) ≤ k ^ (5 * B.upper) := by
  have h := (isLittleO_log_rpow_atTop (upper_pos B)).const_mul_left C
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1), eventually_gt_atTop 0] with k h hk
  have hc : C * log k ≤ k ^ B.upper := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hk B.upper), one_mul] using h
  rw [show 5 * B.upper = B.upper + 4 * B.upper by ring, rpow_add hk]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Bound on the price used in `encode_price`, independently of
the payload, denominator and any selection of conjugates. -/
theorem correction_small (hr : 0 < R) :
    ∀ᶠ k : ℝ in atTop, correction (code B e r R k) n ≤ k ^ (5 * B.upper) := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (R : ℝ),
    log_margin B (overhead n R)] with k hk hR hm
  exact (correction_bound B e r R n hk hr hR).trans hm

/-- Fit any input whose logarithmic price has the indicated strict
exponent margin into the encoder's auxiliary allowance. -/
theorem enough_bits {y : ℝ} (hy : y < 4 * pitch e B.upper) (C : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ L : ℝ, L ≤ C * k ^ y → exp L < 2 ^ (code B e r R k).N := by
  have hl := log_pos one_lt_two
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hy)).eventually_gt_atTop (C / log 2)] with k hk h
  intro L hL
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hl).mp h) (rpow_pos_of_pos hk y)
  rw [← log_lt_log_iff (exp_pos _) (by positivity), log_exp, log_pow, bits_eq B e r R hk.le]
  refine (hL.trans_lt hh).trans_le ?_
  rw [mul_right_comm, ← rpow_add hk, sub_add_cancel]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hl.le

/-- Both code types are funded eventually at this cutoff. -/
theorem funded (hr : 0 < r) (hR : r ≤ R) :
    ∀ᶠ k : ℝ in atTop, (code B e r R k).Funded n := by
  have hy : 5 * B.upper < 4 * pitch e B.upper := by linarith [upper_pos B, (pitch_range B e).1]
  filter_upwards [eventually_ge_atTop 1, enough_bits B e r R hy 1,
    correction_small B e r R n (hr.trans_le hR)] with k hk h hsmall
  have hm := mild B e r R hk
  refine ⟨hm, hr, hR, (correction_le_of_mild hm (hr.trans_le hR)).trans_lt (h _ ?_)⟩
  rwa [one_mul]

end
end SectionConjecture.LogBound.Coding.code
