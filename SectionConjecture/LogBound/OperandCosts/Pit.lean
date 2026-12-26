import SectionConjecture.LogBound.MarkedCatalogue.MergedBudgets
import SectionConjecture.LogBound.PriceBounds.Cutoffs

/-!
# The pit of a merged operand budget

The point and seed poles are charged at the cusp depth. The bound on the moving order
pays the part proportional to the number of modes, with a separate fixed charge.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

open Filter OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux PriceBounds

variable {J K : Type} [Fintype J] [DecidableEq J] [Field K] [NumberField K] {e : J → ℕ+}
variable {k g C C' R R' F : ℝ} {b j m : ℕ}

/-- The pit of the point, seed and terminal gates in signal units. The point and seed poles
are supported at the cusp. The moving order pays `10 * (R + R')`, with `k⁻¹` available for the
fixed charge. See trchoice 34–107 and 165–207, trmean 190–222 and Addendum Proposition 44. -/
theorem merged_pit_le_of_fixed (hk : 2 ≤ k) (hm : 2 ≤ m) (hg : 1 ≤ g)
    (c : Cutoffs k (Flags.Amplitude.dyadic m) b j)
    {s point seed terminal : GrowthBudget K e} (S : J → ℝ) (j₀ : J) {k₁ k₂ : ℕ}
    (hs : s = point.merge (seed.merge terminal))
    (hpoint : point.m = MovingGates.pin e j₀ k₁) (hseed : seed.m = MovingGates.pin e j₀ k₂)
    (hS : S j₀ ≤ k) (hpoles : (k₁ : ℝ) + k₂ ≤ C + R * 2 ^ c.moving)
    (hterminal : terminal.pit S ≤ (C' + R' * 2 ^ c.moving) * k)
    (hR : 0 ≤ R) (hR' : 0 ≤ R') (hF : k⁻¹ + 10 * (R + R') ≤ F)
    (hfixed : tick b * (5 * ((C + C') * k)) ≤ k⁻¹ * signal k j) :
    tick b * (5 * s.pit S) ≤ signal k j * F := by
  have hk₀ : 0 < k := by linarith only [hk]
  have hsignal := (signal_pos (show 1 < k by linarith only [hk]) j).le
  have hparts : s.pit S ≤ (C + C') * k + (R + R') * (2 : ℝ) ^ c.moving * k := by
    rw [MergedBudgets.pit_parts S j₀ hs hpoint hseed]
    calc
      _ ≤ k * ((k₁ : ℝ) + k₂) + (C' + R' * 2 ^ c.moving) * k :=
        add_le_add (mul_le_mul_of_nonneg_right hS (by positivity)) hterminal
      _ ≤ k * (C + R * 2 ^ c.moving) + (C' + R' * 2 ^ c.moving) * k :=
        add_le_add (mul_le_mul_of_nonneg_left hpoles hk₀.le) le_rfl
      _ = _ := by ring
  have hcut : tick b * (2 : ℝ) ^ c.moving * k ≤ 2 * signal k j :=
    (le_div_iff₀ hk₀).mp (c.orders hk hg (dyadic_paired_le hm)).cutoff
  have hmoving : tick b * (5 * ((R + R') * (2 : ℝ) ^ c.moving * k)) ≤
      signal k j * (10 * (R + R')) := calc
    _ = (tick b * (2 : ℝ) ^ c.moving * k) * (5 * (R + R')) := by ring
    _ ≤ (2 * signal k j) * (5 * (R + R')) :=
      mul_le_mul_of_nonneg_right hcut (mul_nonneg (by norm_num) (add_nonneg hR hR'))
    _ = _ := by ring
  calc
    _ ≤ tick b * (5 * ((C + C') * k + (R + R') * 2 ^ c.moving * k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hparts (by norm_num)) (tick_pos b).le
    _ = tick b * (5 * ((C + C') * k)) +
        tick b * (5 * ((R + R') * 2 ^ c.moving * k)) := by ring
    _ ≤ k⁻¹ * signal k j + signal k j * (10 * (R + R')) := add_le_add hfixed hmoving
    _ = signal k j * (k⁻¹ + 10 * (R + R')) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF hsignal

/-- The fixed charge is eventually small with one start for every replica, dyadic level
and choice of merged budget satisfying the bounds. See trchoice 34–107 and 165–207,
trmean 190–222 and Addendum Proposition 44. -/
theorem eventually_merged_pit_le (hk : 2 ≤ k) (C C' : ℝ) :
    ∀ᶠ b in atTop, ∀ {j m : ℕ} {g R R' F : ℝ}
      (c : Cutoffs k (Flags.Amplitude.dyadic m) b j)
      {s point seed terminal : GrowthBudget K e} (S : J → ℝ) (j₀ : J) {k₁ k₂ : ℕ},
      2 ≤ m → 1 ≤ g → s = point.merge (seed.merge terminal) →
      point.m = MovingGates.pin e j₀ k₁ → seed.m = MovingGates.pin e j₀ k₂ →
      S j₀ ≤ k → (k₁ : ℝ) + k₂ ≤ C + R * 2 ^ c.moving →
      terminal.pit S ≤ (C' + R' * 2 ^ c.moving) * k →
      0 ≤ R → 0 ≤ R' → k⁻¹ + 10 * (R + R') ≤ F →
      tick b * (5 * s.pit S) ≤ signal k j * F := by
  filter_upwards [PriceBounds.fixed hk (5 * ((C + C') * k))] with b hb
  intro j m g R R' F c s point seed terminal S j₀ k₁ k₂ hm hg hs hpoint hseed hS hpoles
    hterminal hR hR' hF
  exact merged_pit_le_of_fixed hk hm hg c S j₀ hs hpoint hseed hS hpoles hterminal
    hR hR' hF (hb j)

end SectionConjecture.LogBound.OperandCosts
