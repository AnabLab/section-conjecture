import SectionConjecture.LogBound.PriceRows.Limits

/-!
# The two orders on the replica scale

§20, §23.4 and Supplement 5, Propositions 43–44. Translate
from the cloud temperature to the normalization in [S] and
VolumeComparison. The replica factor cancels.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales

variable {k q D T H G F C W : ℝ}

variable {b j : ℕ}

/-- Replica-dependent order bounds from §§20 and 23.4, in the
units of the scored rows. Here D is the moving order and T is the
Taylor order. The coefficient G can also cover subpower losses. -/
structure Orders (k : ℝ) (b j : ℕ) (D T G : ℝ) : Prop where
  factor : 1 ≤ G
  moving : 0 ≤ D
  degree : 1 ≤ T
  cutoff : tick b * D ≤ 2 * signal k j / k
  taylor : tick b * T ≤ G * signal k j / k ^ 9

/-- Cloud temperature in the original units of §20. -/
def temperature (b j : ℕ) := tick b / (√2) ^ j

/-- Passing to the signal normalization divides both sides
by precisely the same replica factor. -/
theorem rescale (k : ℝ) (b j : ℕ) (D : ℝ) :
    temperature b j * D / (k * √(Real.log k)) = tick b * D / signal k j := by
  rw [temperature, signal]
  ring

/-- Rescale the two order bounds without any loss at large j. -/
theorem Orders.of_raw (hk : 2 ≤ k) (hG : 1 ≤ G) (hD : 0 ≤ D) (hT : 1 ≤ T)
    {ε : ℝ} (he : ε ≤ 1)
    (h : temperature b j * D ≤ 2 * ε * √(Real.log k))
    (ht : temperature b j * T ≤ G * (k * √(Real.log k)) / k ^ 9) :
    Orders k b j D T G := by
  have hp : 0 < k := by linarith
  have htick : 0 < (√2 : ℝ) ^ j := by positivity
  refine ⟨hG, hD, hT, ?_, ?_⟩
  · have hu : temperature b j * D ≤ 2 * 1 * √(Real.log k) :=
      h.trans (by gcongr)
    rw [temperature, div_mul_eq_mul_div, div_le_iff₀ htick] at hu
    exact hu.trans_eq (by rw [signal]; field_simp)
  · rw [temperature, div_mul_eq_mul_div, div_le_iff₀ htick] at ht
    exact ht.trans_eq (by rw [signal]; ring)

/-- The offset that is constant in the cloud index can depend
arbitrarily on k. For this one term the same cutoff even works
simultaneously for every replica. -/
theorem fixed (hk : 2 ≤ k) (C : ℝ) :
    ∀ᶠ b in atTop, ∀ j, tick b * C ≤ k⁻¹ * signal k j := by
  have hp : 1 < k := by linarith
  have hz := signal_pos hp 0
  have h₀ := tick_tendsto.mul_const C
  rw [zero_mul] at h₀
  have pk : 0 < k := zero_lt_one.trans hp
  filter_upwards [h₀.eventually_le_const (show 0 < k⁻¹ * signal k 0 by positivity)] with b hb
  intro j
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [signal, signal, pow_zero]
  have h : 1 ≤ (√2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  gcongr

end
end SectionConjecture.LogBound.PriceBounds
