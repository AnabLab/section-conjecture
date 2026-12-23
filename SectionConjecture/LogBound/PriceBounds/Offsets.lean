import SectionConjecture.LogBound.PriceBounds.Orders

/-!
# Offset terms in the scored rows

§23.4, Lemma 23.1 and addendum Proposition 44. Work before
conditioning and before the growth factor for the threshold.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales

variable {k q D T H G F C W : ℝ}

variable {b j : ℕ}

/-- In (23.1) and (23.2) it suffices to pay for the moving
height at depth k. The smaller depth used for the slopes will
also pay for this term. -/
theorem Orders.motion (hk : 2 ≤ k) (o : Orders k b j D T G) (hH : 1 ≤ H)
    (hq : H / k ≤ q) :
    tick b * (D * H + Real.log (2 * D)) ≤ 6 * q * signal k j := by
  have hp := o.moving
  have hR := (signal_pos (show 1 < k by linarith) j).le
  have h : Real.log (2 * D) ≤ 2 * D * H :=
    (Real.log_le_self (by positivity)).trans (le_mul_of_one_le_right (by positivity) hH)
  calc
    _ ≤ tick b * (D * H + 2 * D * H) := by
      have := tick_pos b
      gcongr
    _ = (tick b * D) * (3 * H) := by ring
    _ ≤ (2 * signal k j / k) * (3 * H) :=
      mul_le_mul_of_nonneg_right o.cutoff (by linarith)
    _ = 6 * (H / k) * signal k j := by ring
    _ ≤ _ := by gcongr

/-- The variable logarithmic centre only enters the offset.
Even the larger height k is absorbed by the Taylor order. -/
theorem Orders.logarithmic (hk : 2 ≤ k) (o : Orders k b j D T G)
    (hq : k⁻¹ ≤ q) :
    tick b * ((1 + T) * k) ≤ 2 * G * q * signal k j := by
  have hp : 1 ≤ k := by linarith
  have hT := o.degree
  have hG := o.factor
  have hR := signal_pos (show 1 < k by linarith) j
  have hs : k ^ 2 ≤ k ^ 9 := pow_le_pow_right₀ hp (by decide)
  have ht : k / k ^ 9 ≤ q := by
    refine le_trans ?_ hq
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul, sq] using hs
  calc
    _ ≤ tick b * ((T + T) * k) := by
      have := tick_pos b
      gcongr
    _ = (tick b * T) * (2 * k) := by ring
    _ ≤ (G * signal k j / k ^ 9) * (2 * k) :=
      mul_le_mul_of_nonneg_right o.taylor (by positivity)
    _ = 2 * G * (k / k ^ 9) * signal k j := by ring
    _ ≤ _ := by gcongr

/-- A common factor for the offsets and slopes. -/
def charge (G : ℝ) := 9 * G ^ 2

/-- Include the constant, the moving expansion and the
logarithmic centre. The result has no replica-dependent loss. -/
theorem Orders.offset (hk : 2 ≤ k) (o : Orders k b j D T G)
    (hH : 1 ≤ H) (hq : k⁻¹ ≤ q) (hr : H / k ≤ q)
    (hf : tick b * C ≤ k⁻¹ * signal k j)
    (hb : W ≤ C + G * (D * H + Real.log (2 * D)) + G * ((1 + T) * k)) :
    tick b * W ≤ charge G * q * signal k j := by
  have hG := o.factor
  have hR := signal_pos (show 1 < k by linarith) j
  have pq : 0 ≤ q := le_trans (by positivity) hq
  have h₁ := o.motion hk hH hr
  have h₂ := o.logarithmic hk hq
  have h₃ : 1 + 6 * G + 2 * G ^ 2 ≤ charge G := by
    unfold charge
    nlinarith
  calc
    _ ≤ tick b * (C + G * (D * H + Real.log (2 * D)) + G * ((1 + T) * k)) :=
      mul_le_mul_of_nonneg_left hb (tick_pos b).le
    _ = tick b * C + G * (tick b * (D * H + Real.log (2 * D))) +
        G * (tick b * ((1 + T) * k)) := by ring
    _ ≤ q * signal k j + G * (6 * q * signal k j) + G * (2 * G * q * signal k j) := by
      have := hf.trans (mul_le_mul_of_nonneg_right hq hR.le)
      gcongr
    _ = (1 + 6 * G + 2 * G ^ 2) * q * signal k j := by ring
    _ ≤ _ := by gcongr

end
end SectionConjecture.LogBound.PriceBounds
