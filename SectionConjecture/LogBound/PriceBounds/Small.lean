import SectionConjecture.LogBound.PriceBounds.Windows

/-!
# Uniform margin at the receiving place

(23.3), the specialized row in §23.5 and addendum
Proposition 44. This is a pointwise estimate.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales

variable {k q D T H G F C W : ℝ}

variable {B : Band}

/-- Charge at the finite place, with the actual factor k^a. -/
def tolerance (B : Band) (k a s G : ℝ) := charge G * localBound B k a s

/-- A bound independent of the two selected exponents.
The far weaker exponent -3/4 suffices for the convergence
criterion of [S]; the sharp estimate still pays the row. -/
theorem localSmall (hk : 1 ≤ k) {a s : ℝ} (h : B.admits a s) :
    localBound B k a s ≤ 2 * k ^ (-(3 / 4 : ℝ)) := by
  have he := (B.admitted_common h).slope
  have ha := h.1.2
  have hg := B.gamma.2
  unfold Band.upper at he ha
  rw [localBound_eq B hk, two_mul]
  apply add_le_add
  · apply Real.rpow_le_rpow_of_exponent_le hk
    unfold Band.upper
    linarith
  · apply Real.rpow_le_rpow_of_exponent_le hk
    linarith

/-- The strict local margin holds at all sufficiently large
scales for the full list, without a lower bound on the cloud
index. This permits the same numerical comparison for all units. -/
theorem small (B : Band) (m : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ k : ℝ in atTop, ∀ a s G : ℝ, B.admits a s → 0 ≤ G →
      G ≤ C * (1 + Real.log k) ^ m → 2 * tolerance B k a s G < 1 := by
  have ht := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1 / 4 by norm_num)).const_mul 36
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ), polylog m hC (show (0:ℝ) < 1 / 2 by norm_num),
    ht.eventually_lt_const zero_lt_one] with k hk he h
  intro a s G hs hg hG
  have hp := zero_lt_one.trans_le hk
  have hl : 0 ≤ localBound B k a s := by unfold localBound; positivity
  calc
    _ ≤ 2 * (9 * k ^ (1 / 2 : ℝ) * (2 * k ^ (-(3 / 4 : ℝ)))) := by
      have h₁ := he G hg hG
      have h₂ := localSmall hk hs
      unfold tolerance charge
      gcongr
    _ = 36 * (k ^ (1 / 2 : ℝ) * k ^ (-(3 / 4 : ℝ))) := by ring
    _ = 36 * k ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hp]; norm_num
    _ < 1 := h

end
end SectionConjecture.LogBound.PriceBounds
