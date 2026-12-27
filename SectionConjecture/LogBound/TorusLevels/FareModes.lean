import SectionConjecture.LogBound.TorusLevels.CuspFare
import SectionConjecture.LogBound.TraceCharts.SeedModes

/-!
# Uniform charge at the moving cutoff

Trchoice 89–97. The walks and jet multipliers are bounded before the
scale. The fixed term of the pole count needs a bound only at fixed scale,
before the cloud. The same bound then works for every replica.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots.CuspFare

open Filter OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open TraceCharts PriceRows RowLaws Scales PriceBounds

/-- The two scalar tests of issued_fares, applied with their respective
bounds on walk length, multiplier and fixed pole charge. -/
theorem mode_pit {k : ℕ} (hk : 2 ≤ (k : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (c₀ l₀ : ℕ) (F : ℝ) :
    ∀ᶠ b in atTop, ∀ {v : Parameters} {band : Band} {N : ℕ} (P : ProgramModes v band N k)
      (x : band.ProgramMode N) (hb : P.orders.start ≤ b) (j : ℕ)
      {J : Type} (f : CuspFare J) (l c d : ℕ) (S : ℝ),
      c ≤ c₀ → l ≤ l₀ → (f.fare.1 : ℝ) ≤ F → S ≤ C * k →
      d = 2 ^ (P.cutoffs x hb j).moving →
      tick b * (5 * (S * (f.count l c d : ℝ))) ≤ signal k j * (5 * seedRate C c₀ l₀) := by
  filter_upwards [gate_cost hk (C * k * F)] with b h
  intro v band N P x hb j J f l c d S hc hl hf hS hd
  subst d
  obtain ⟨o, hG, hp⟩ := mode_orders P x hb j c₀ l₀ F
  let V := 60 * l₀ * (c₀ + 1 : ℝ)
  let D := (2 : ℝ) ^ (P.cutoffs x hb j).moving
  let T := (2 : ℝ) ^ (P.cutoffs x hb j).taylor
  let d := (2 : ℕ) ^ (P.cutoffs x hb j).moving
  have hV : 0 ≤ V := by unfold V; positivity
  have hpaid : S * (f.count l c d : ℝ) ≤ seedRate C c₀ l₀ * signal k j / tick b := by
    calc
      _ ≤ C * k * (V * (D + T) + F) :=
        mul_le_mul hS ((hp c hc).2 l hl f.fare.1 hf) (Nat.cast_nonneg _) (by positivity)
      _ = C * k * F + (D + T) * ((C * V) * k) := by ring
      _ ≤ _ := h j o hG (mul_nonneg hC hV)
  have h' := (le_div_iff₀ (tick_pos b)).mp hpaid
  calc
    _ = 5 * ((S * (f.count l c d : ℝ)) * tick b) := by ring
    _ ≤ 5 * (seedRate C c₀ l₀ * signal k j) := mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = _ := by ring

end SectionConjecture.LogBound.OperandSheets.HSlots.CuspFare
end
