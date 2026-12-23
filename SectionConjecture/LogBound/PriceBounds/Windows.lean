import SectionConjecture.LogBound.PriceBounds.Format

/-!
# Window factors and the loss exponent

(12.2), §23.5 and addendum Lemma 21. One scale cutoff covers
the whole finite list, before any replica or angle is selected.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales

variable {k q D T H G F C W : ℝ}

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited

variable {hk : 2 ≤ k} {b j : ℕ} {L : ℝ} {a : Suite hk b j}

variable {B : Band} {u N Z : ℝ}

/-- The number of window pairs is bounded using only the lower
endpoint of the allowed depth range. -/
theorem windows (hk : 1 ≤ k) {a s : ℝ} (h : B.admits a s) :
    (k / k ^ s) ^ 2 ≤ (k ^ B.δ) ^ 2 := by
  have hp := zero_lt_one.trans_le hk
  have h₀ : k / k ^ s ≤ k ^ B.δ := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le hk
      (show 1 - s ≤ B.δ by linarith [h.2.1])
    rwa [Real.rpow_sub hp, Real.rpow_one] at h₁
  gcongr

/-- A fixed polylogarithmic coefficient can be absorbed in
the loss exponent even after both slope and depth conversions. -/
theorem polylog (m : ℕ) (hC : 0 ≤ C) (hu : 0 < u) :
    ∀ᶠ k : ℝ in atTop, ∀ G : ℝ, 0 ≤ G → G ≤ C * (1 + Real.log k) ^ m → G ^ 2 ≤ k ^ u := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (half_pos hu)).const_mul_left
    (C * 2 ^ m)
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop (Real.exp 1)] with k he hk
  have hp := (Real.exp_pos _).trans_le hk
  have hl : 1 ≤ Real.log k := (Real.le_log_iff_exp_le hp).mpr hk
  have hn : 0 ≤ Real.log k := zero_le_one.trans hl
  change ‖C * 2 ^ m * (Real.log k ^ (m : ℝ))‖ ≤ 1 * ‖k ^ (u / 2)‖ at he
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), one_mul,
    Real.norm_of_nonneg (by positivity)] at he
  intro G hg hG
  have h' : G ≤ k ^ (u / 2) := by
    calc
      _ ≤ C * (1 + Real.log k) ^ m := hG
      _ ≤ C * (2 * Real.log k) ^ m := by gcongr; linarith
      _ = C * 2 ^ m * Real.log k ^ m := by rw [mul_pow, mul_assoc]
      _ ≤ _ := he
  calc
    _ ≤ (k ^ (u / 2)) ^ 2 := by gcongr
    _ = k ^ u := by rw [sq, ← Real.rpow_add hp, add_halves]

/-- Choose F and the polylogarithmic bound before the loss.
The cutoff in k does not depend on the actual s, Z, N or G. -/
theorem eventualFormat (B : Band) (hF : 1 ≤ F) (m : ℕ) (hC : 0 ≤ C) (hu : 0 < u) :
    ∀ᶠ k : ℝ in atTop, ∀ a s N Z G : ℝ, B.admits a s → 0 ≤ N → N ≤ F →
      0 ≤ Z → Z ≤ F * (k / k ^ s) ^ 2 → 0 ≤ G → G ≤ C * (1 + Real.log k) ^ m →
      FormatBound B k u F N Z G := by
  filter_upwards [eventually_ge_atTop (1:ℝ), polylog m hC hu] with k hk h
  intro a s N Z G ha hn hf hz hw hg hl
  exact ⟨hF, hn, hf, hz, hw.trans (mul_le_mul_of_nonneg_left (windows hk ha) (by positivity)),
    (h G hg hl).trans (le_mul_of_one_le_left (by positivity) hF)⟩

end
end SectionConjecture.LogBound.PriceBounds
