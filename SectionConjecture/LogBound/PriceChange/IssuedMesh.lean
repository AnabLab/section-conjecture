import SectionConjecture.LogBound.PriceChange.PacketMesh
import SectionConjecture.LogBound.PriceBounds.Rates

/-!
# Reserving both ramp depths and the time depth before the scale

Trchoice 61–91. A single upper bound on the exponent covers both
the projected dyadic bands and the time power. It also admits
orders already paid at the ordinary height.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.RoleSlots.Orders

open OAI.NumberTheory.Transcendence PeriodBounds Scales PriceBounds

noncomputable section

/-- Fix this coefficient before the choice of a temperature, alternative
or receiver. The logarithmic bound applies from the first scale. -/
def bandCharge (B : Band) : ℝ := max 1 (1 / (6 * B.upper * Real.log 2))

variable {B : Band} {k H : ℝ}

/-- A single band at either of the two allowed sizes. -/
theorem band_charge (hk : 1 ≤ k) (hH : ordinary B k ≤ H) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ k ∨ (n : ℝ) ≤ ordinary B k) :
    (n : ℝ) ≤ bandCharge B * H := by
  have hp : 0 < 6 * B.upper := by
    have := B.gamma.1
    unfold Band.upper
    positivity
  have h₀ : 0 ≤ H := zero_le_one.trans ((ordinary_one B hk).trans hH)
  rcases hn with e | e
  · have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h := (Real.log_le_log (by positivity) e).trans
      (Real.log_le_rpow_div (zero_lt_one.trans_le hk) hp)
    rw [Real.log_pow] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _) h₀)
    rw [one_div, inv_mul_eq_div, div_mul_eq_div_div]
    exact (le_div_iff₀ hl).mpr (h.trans (div_le_div_of_nonneg_right hH hp.le))
  · exact (e.trans hH).trans (le_mul_of_one_le_left h₀ (le_max_left _ _))

/-- One inequality gives the mesh estimates at each of the two
endpoints on both lists. Use the same level for the arc time root. -/
theorem issued_mesh {I : Type} [Fintype I] (em es : ℕ+) (r₀ : ℕ) (b : I → ℕ)
    (hk : 1 ≤ k) (hH : ordinary B k ≤ H)
    (hb : ∀ i, (2 : ℝ) ^ b i ≤ k ∨ (b i : ℝ) ≤ ordinary B k)
    {M : ℝ} (hM : bandCharge B ≤ M) :
    Real.log ((withTime em es r₀ b).mesh : ℕ) ≤
      max (r₀ : ℝ) M * Real.log 2 * H := by
  have one := (ordinary_one B hk).trans hH
  refine mesh_log em es r₀ b one fun i => ?_
  exact (band_charge hk hH (hb i)).trans (mul_le_mul_of_nonneg_right hM (zero_le_one.trans one))

end
end SectionConjecture.LogBound.PriceChange.RoleSlots.Orders
