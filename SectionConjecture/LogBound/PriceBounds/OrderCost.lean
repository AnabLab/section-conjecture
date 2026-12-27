import SectionConjecture.LogBound.PriceBounds.Orders

/-!
# Cost of a moving gate on the replica scale

At the orders of §23.4, a fixed offset and a cost linear in the two
orders at depth proportional to k fit a single multiple of the signal.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceBounds

open Filter OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison PriceRows

/-- The cloud cutoff absorbs the fixed offset independently of the replica,
the orders and the nonnegative coefficient of the depth. -/
theorem gate_cost {k : ℝ} (hk : 2 ≤ k) (C : ℝ) :
    ∀ᶠ b in atTop, ∀ (j : ℕ) {D T G P : ℝ}, Orders k b j D T G → G ≤ k ^ 8 → 0 ≤ P →
      C + (D + T) * (P * k) ≤ (1 + 3 * P) * (units hk b j).R / (units hk b j).lam := by
  have hk' : 1 < k := by linarith
  have pk : 0 < k := zero_lt_one.trans hk'
  filter_upwards [fixed hk C] with b hb
  intro j D T G P o hG hP
  have hs := signal_pos hk' j
  have hc : tick b * C ≤ signal k j :=
    (hb j).trans (mul_le_of_le_one_left hs.le (inv_le_one_of_one_le₀ hk'.le))
  have ht : tick b * T ≤ signal k j / k := by
    calc
      _ ≤ G * signal k j / k ^ 9 := o.taylor
      _ ≤ k ^ 8 * signal k j / k ^ 9 := by gcongr
      _ = signal k j / k := by field_simp
  have hdt : tick b * (D + T) ≤ 3 * signal k j / k := by
    rw [mul_add]
    exact (add_le_add o.cutoff ht).trans_eq (by ring)
  apply (le_div_iff₀ (tick_pos b)).2
  calc
    _ = tick b * C + tick b * (D + T) * (P * k) := by ring
    _ ≤ signal k j + (3 * signal k j / k) * (P * k) :=
      add_le_add hc (mul_le_mul_of_nonneg_right hdt (by positivity))
    _ = (1 + 3 * P) * signal k j := by field_simp

end SectionConjecture.LogBound.PriceBounds
