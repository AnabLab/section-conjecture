import SectionConjecture.LogBound.PriceChange.RatesCommon

/-!
# Pay a slope on the lead H list at the actual role

The time coordinate has height one and its own exponent. Every correction
coordinate uses ordinary height with ramp, as does each shared coordinate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.RoleSlots.Depths

open OperandCosts CostedLists

/-- An unscaled slope on the time, error or common part of the lead chart. -/
theorem rates_arcCharge {Δ : Type} [DecidableEq Δ] (D : Depths) (rt : PacketRates)
    {k s g H v C₀ : ℝ} (paid : rt.Paid k g) (hC₀ : 0 < C₀) (hk : 1 ≤ k) (hs : s ≤ 1)
    (hSs : D.Ss.val = C₀ * k) (hSm : D.Sm.val = C₀ * k) (haux : D.auxiliary.val = C₀ * k)
    (hfloor : rt.floor ≤ D.pitchFloor C₀)
    (he : rt.floor ≤ D.error.val) (ht : rt.floor ≤ D.time.val)
    (hH : 1 ≤ H) (y : Arc Δ)
    (hv : rt.Covers k ((v + 1) / (if y = RoleSlots.time then 1 else H))) :
    AxisCharge g (if y = RoleSlots.time then 1 else H)
      (if y = RoleSlots.time then k ^ D.a else k ^ s) v
      (D.arc k s y) := by
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hg₀ : 0 ≤ g := zero_le_one.trans paid.one
  rcases y with (_ | e) | c
  · have h : (Sum.inl none : Arc Δ) = RoleSlots.time := rfl
    simp only [h, ↓reduceIte] at hv ⊢
    have hpow : 0 < k ^ D.a := Real.rpow_pos_of_pos hk₀ _
    refine AxisCharge.of_axis ⟨hpow, paid.slope le_rfl hv, ?_⟩
    calc k ^ D.a ≤ g * rt.floor * k ^ D.a := le_mul_of_one_le_left hpow.le paid.pitch
      _ ≤ g * D.time.val * k ^ D.a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hg₀) hpow.le
      _ = g * (D.time.val * k ^ D.a) := mul_assoc _ _ _
  · have h : (Sum.inl (some e) : Arc Δ) ≠ RoleSlots.time := fun h => by cases h
    simp only [h, ↓reduceIte] at hv ⊢
    have hpow : 0 < k ^ s := Real.rpow_pos_of_pos hk₀ _
    have hks : k ^ s ≤ k := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk hs
    refine AxisCharge.of_axis ⟨hpow, paid.slope hH hv, ?_⟩
    calc k ^ s ≤ g * rt.floor * k := hks.trans (le_mul_of_one_le_left hk₀.le paid.pitch)
      _ ≤ g * D.error.val * k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hg₀) hk₀.le
      _ = g * (D.error.val * k) := mul_assoc _ _ _
  · have h : (Sum.inr c : Arc Δ) ≠ RoleSlots.time := fun h => by cases h
    simp only [h, ↓reduceIte] at hv ⊢
    exact D.rates_axisCharge rt paid hC₀ hk hs hSs hSm haux hfloor hH hv c

end SectionConjecture.LogBound.PriceChange.RoleSlots.Depths
