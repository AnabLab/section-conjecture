import SectionConjecture.LogBound.PriceChange.ArithmeticScalar
import SectionConjecture.LogBound.PriceChange.GroupBudget

/-!
# The stationary scalar factor on a paid H bank

Trmean 190–268 and 316–323, Lemma 22.4 (addendum, Proposition 42).
Choose a single day threshold for the
reference scalar evaluation, before the replica, alphabet, and embedding.
The price of the whole bank bounds the pole of this one factor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.Program

open Filter OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux HodgeBounds
open scoped Classical

/-- The scalar evaluation and its inverse use the same allowance.
The cutoff is uniform in the embedding and the registered bank. -/
theorem eventually_scalar_at_bank {k η J α : ℝ} (s : Program k η J α) (hk : 2 ≤ k) :
    ∀ᶠ i in atTop, ∀ (n j : ℕ) {K Y : Type} [Field K] [NumberField K] [Fintype Y]
      (φ : K →+* qbar) (τ : qbar →+* ℂ) (e : Y → ℕ+) (ξ : Bool ↪ Y)
      (S : Y → ℝ) (u : GrowthBudget K e) (F : ℝ),
      1 ≤ F → (∀ y, 0 < S y) → e ∘ ξ = CompositeHeights.mesh s.P.e →
      (s.scalarBudget φ n i (s.P.cutback s.d)).rename ξ e ≤ u →
      VolumeComparison.tick i * (5 * u.pit S) ≤ signal k j * F →
      let cost := s.scalarBudget φ n i (s.P.cutback s.d)
      Real.exp (cost.b none (τ.comp φ) + cost.pit (S ∘ ξ)) ≤
        Real.exp (F * signal k j / VolumeComparison.tick i) := by
  -- The archimedean offset is independent of the field, replica and day.
  let c := (s.scalarBudget s.φ 0 0 (s.P.cutback s.d)).b none (s.σ.comp s.φ)
  have hk' : 1 < k := lt_of_lt_of_le (by norm_num) hk
  have h₀ := signal_pos hk' 0
  have hc := VolumeComparison.tick_tendsto.mul_const c
  rw [zero_mul] at hc
  filter_upwards [hc.eventually_lt_const (half_pos h₀)] with i hi
  intro n j K Y _ _ _ φ τ e ξ S u F hF hS he hu hp
  let cost := s.scalarBudget φ n i (s.P.cutback s.d)
  have hcost : cost.pit (S ∘ ξ) ≤ u.pit S := by
    rw [← PriceChange.GroupBudget.pit_rename cost ξ he (show S ∘ ξ = S ∘ ξ from rfl)]
    exact depth_mono_right e (show 0 ≤ S from fun y => (hS y).le) hu.1
  have hsig : signal k 0 ≤ signal k j * F := by
    calc
      signal k 0 ≤ (√2) ^ j * signal k 0 :=
        le_mul_of_one_le_left h₀.le (one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num)))
      _ = signal k j := by simp only [signal, pow_zero, one_mul, mul_assoc]
      _ ≤ signal k j * F := le_mul_of_one_le_right (signal_pos hk' j).le hF
  have ht := VolumeComparison.tick_pos i
  change Real.exp (c + cost.pit (S ∘ ξ)) ≤ Real.exp (F * signal k j / VolumeComparison.tick i)
  rw [Real.exp_le_exp, le_div_iff₀ ht]
  linarith only [hi, h₀, hsig, hp, mul_le_mul_of_nonneg_left hcost ht.le]

end SectionConjecture.LogBound.SeedEstimates.Program
