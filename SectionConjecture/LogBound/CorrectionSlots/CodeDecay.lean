import SectionConjecture.LogBound.Coding.BandCode
import SectionConjecture.LogBound.TorusExpansion.PlaybackBudget
import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolylogTruncation

/-!
# The physical encoder cutoff gives the common playback tolerance

The lower bound on the ramp exponent holds for the whole admitted
interval. Its sum with the cutoff exponent exceeds the exponent of
the time-series error, uniformly in the chosen pair.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Real Scales TorusExpansion
open OAI.NumberTheory.Transcendence Arith PadicSchanuel

/-- For every admitted exponent, the first power is at most one half
and the tail at the actual encoding cutoff fits the time-series tolerance. -/
theorem eventually_code_decay (B : Band) (R : ℕ) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      Encoding.decay k s 0 ≤ 1/2 ∧
      Encoding.decay k s (code B true R R k).K ≤ playbackError B k := by
  have gap : 1 + B.lower / 5 < 1 + B.upper := by
    unfold Band.lower
    linarith only [code.upper_pos B]
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_mul_rpow_lt gap 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 10 by norm_num)).eventually
      (eventually_ge_atTop (2 : ℝ))] with k hk room depth
  intro α s adm
  have range := B.admitted_common adm
  have pos := zero_lt_one.trans_le hk
  constructor
  · have hs : 2 ≤ k ^ s := depth.trans (rpow_le_rpow_of_exponent_le hk range.floor.le)
    have h : 2 ≤ exp (k ^ s / 2) := by linarith only [hs, add_one_le_exp (k ^ s / 2)]
    simpa only [Encoding.decay, Nat.cast_zero, zero_add, mul_one, exp_neg, one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h
  · rw [Encoding.decay, playbackError, exp_le_exp, neg_le_neg_iff]
    have cut : k ^ (4 * B.upper) ≤ ((code B true R R k).K : ℝ) + 1 := by
      rw [code.cutoff_eq B true R R pos.le]
      exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
    have power := rpow_le_rpow_of_exponent_le hk range.shift
    rw [rpow_add pos (4 * B.upper) s] at power
    have total := power.trans (mul_le_mul_of_nonneg_right cut (rpow_pos_of_pos pos s).le)
    linarith only [room, total]

end SectionConjecture.LogBound.Coding.SmallColumns
