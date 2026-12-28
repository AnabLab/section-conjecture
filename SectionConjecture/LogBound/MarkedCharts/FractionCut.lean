import OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer.Transport

/-!
# Restricting logarithmic root choices

The generator uses the half-power cover of minus one. Its reduction
and that of a selected logarithm are given by the same power map.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer

/-- Lowering a chosen logarithmic root agrees at every shorter level. -/
theorem fraction_cut {l b : ℕ} (hl : l ≤ b) (z : ℂ) :
    fraction 2 b z ^ (2 ^ (b - l) : ℕ) = fraction 2 l z := by
  unfold fraction
  rw [← Complex.exp_nat_mul, Nat.cast_pow]
  congr 1
  have eq : (2 : ℂ) ^ b = 2 ^ (b - l) * 2 ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  push_cast
  rw [eq]
  field_simp

/-- The positive loop logarithm gives the required generator of the
long level via the factor of order half that level. -/
theorem fraction_half (b : ℕ) :
    fraction 2 (b + 1) tau ^ (2 ^ b : ℕ) = -1 := by
  have h := fraction_cut (l := 1) (b := b + 1) (by omega) tau
  rw [Nat.add_sub_cancel] at h
  rw [h, fraction, tau, pow_one, Nat.cast_ofNat, ← Complex.exp_pi_mul_I]
  congr 1
  ring

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
