import SectionConjecture.LogBound.CostedLists.WireTariff

/-!
# Terminal depth on the arc

Trchoice 61–107, trcal 194–258. Choose one tail for the fixed time
coefficient before the program mode. The common axes and all error
axes already have linear bounds from the same tariff.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open Filter Real PriceChange.RoleSlots CostedLists

/-- Uniformly in the order and in every admitted mode, the time axis
eventually uses at most one copy of the packet scale. -/
theorem Scales.Band.eventually_time_cap (B : Scales.Band) (t : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ {n} (x : B.ProgramMode n), t * k ^ (x.val.val.1 : ℝ) ≤ k := by
  have hu : B.upper < 1 := by
    unfold Scales.Band.upper
    linarith [B.gamma.2]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hu)).eventually_ge_atTop t] with k hk ht
  intro n x
  calc
    _ ≤ k ^ (1 - B.upper) * k ^ (x.val.val.1 : ℝ) :=
      mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (zero_le_one.trans hk) _)
    _ ≤ k ^ (1 : ℝ) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hk)]
      exact Real.rpow_le_rpow_of_exponent_le hk (by linarith [x.admitted.1.2])
    _ = k := Real.rpow_one _

namespace CostedLists.WireTariff

variable (t : WireTariff)

/-- Use the actual number of regular pieces on the issued label. -/
theorem one_copy (k : ℕ) (j : t.paths) {extra : ℕ}
    (count : Fintype.card (t.shape j).Q = extra) :
    t.table.rates.Covers k ((extra : ℝ) * 1) := by
  obtain ⟨he, bound⟩ := t.regular k j
  rw [← count, ← he]
  apply t.table.repeated
  refine le_trans ?_ bound
  have h := Nat.cast_nonneg (α := ℝ) (Fintype.card (t.shape j).Q)
  linarith only [h]

/-- The single terminal ceiling works on all axes, including time.
The tariff may use a smaller coefficient in the lower depth bound. -/
theorem arc_cap {κ s : ℝ} (hk : 1 ≤ κ) (hs : s ≤ 1) (D : Depths)
    (dep : D = Depths.atPitch t.cusp t.delta t.time κ D.a t.hc t.hd t.ht
      (zero_lt_one.trans_le hk)) (time : D.time.val * κ ^ D.a ≤ κ)
    {Δ : Type} (y : Arc Δ) : D.arc κ s y ≤ t.table.rates.ceiling * κ := by
  have hκ := zero_le_one.trans hk
  have h : D.pitchCeiling t.cusp ≤ t.table.rates.ceiling := by
    rw [dep]
    exact (t.pitch (α := D.a) (zero_lt_one.trans_le hk)).2.2.2
  rcases y with (_ | z) | x
  · exact time.trans (le_mul_of_one_le_left hκ ((le_max_left _ _).trans h))
  · have he : D.error.val = D.delta.val := by rw [dep]; rfl
    have hd : D.delta.val ≤ D.pitchCeiling t.cusp :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right ((he.le.trans hd).trans h) hκ
  · have hs₀ : D.Ss.val = t.cusp * κ := by rw [dep]; rfl
    have hm : D.Sm.val = t.cusp * κ := by rw [dep]; rfl
    have ha : D.auxiliary.val = t.cusp * κ := by rw [dep]; rfl
    exact (D.pitch_common_le hk hs hs₀ hm ha x).trans (mul_le_mul_of_nonneg_right h hκ)

end CostedLists.WireTariff
end SectionConjecture.LogBound
end
