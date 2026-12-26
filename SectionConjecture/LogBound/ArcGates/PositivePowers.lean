import SectionConjecture.LogBound.ArcGates.Monomials

/-!
# Ramp costs for nonnegative powers of the digit coordinates

Pocode 148–188 and fxgrid 129–170. The finite encoder has an auxiliary
factorial coordinate as well as a binary base and the denominator shaper.
The factorial may have norm less than one at the selected prime. Since
all its powers in the code are nonnegative, take the positive part of
each log norm. This also works for the inverse gate, which uses the same
input monomials.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open ScalarGates
open Equiv (Perm)

variable {J K : Type} [Fintype J] [Field K] {B : J → ℝ} (x : J → K)
  {v : Option Nat.Primes} (σ : K →+* completedAt v)

/-- The local cost of positive powers per unit of ordinary ramp degree. -/
def positiveEnvelope (B : J → ℝ) (x : J → K) {v : Option Nat.Primes}
    (σ : K →+* completedAt v) : ℝ :=
  ∑ j, B j * log (max 1 ‖σ (x j)‖)

/-- A power of a small coefficient never needs the cost of its inverse. -/
theorem norm_prod_pow_le {b : J → ℕ} {r : ℝ} (hb : ∀ j, (b j : ℝ) ≤ r * B j) :
    ‖σ (∏ j, x j ^ b j)‖ ≤ exp (r * positiveEnvelope B x σ) := by
  rw [map_prod, norm_prod, positiveEnvelope, Finset.mul_sum, exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [map_pow, norm_pow, ← mul_assoc]
  let z := max 1 ‖σ (x j)‖
  have h : 1 ≤ z := le_max_left ..
  refine (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans ?_
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hb j) (log_nonneg h)))
  rw [exp_nat_mul, exp_log (zero_lt_one.trans_le h)]

/-- This estimate has at most the previous global cost. -/
theorem rate_positiveEnvelope [NumberField K] (hB : 0 ≤ B) :
    Rate K (fun _ σ => positiveEnvelope B x σ) (∑ j, B j * (2 * height (x j))) := by
  refine (rate_digitEnvelope hB x).weaken (fun v σ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (log_nonneg (le_max_left ..))) ?_
  intro v σ
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hB j)
  rcases le_total ‖σ (x j)‖ 1 with h | h
  · rw [max_eq_left h, log_one]
    exact abs_nonneg _
  · rw [max_eq_right h]
    exact le_abs_self _

/-- At a finite place where all the coefficients have norm at most
one, this part of the ramp price vanishes. -/
theorem positiveEnvelope_zero (B : J → ℝ) (hx : ∀ j, ‖σ (x j)‖ ≤ 1) :
    positiveEnvelope B x σ = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [max_eq_left (hx j), log_one, mul_zero]

variable {L : Type} [Fintype L]

/-- Bound the input monomial of the powered time and ramp coordinates
with the positive logarithmic price, at its original fractional degree. -/
theorem bill_arcMon_nat (e : L → ℕ+) {h : L → ℝ} (hh : 0 ≤ h)
    {i : L → ℤ} (hi : 0 ≤ i) (u : L) {b : J → ℕ}
    (hb : ∀ j, (b j : ℝ) ≤ rampDeg e u i * B j) :
    Bill e v σ h 0 (rampDeg e u i * (positiveEnvelope B x σ - h u))
      (arcMon i x (fun j => b j)) := by
  refine bill_single (by rw [add_zero]; exact hi) ?_
  simp only [zpow_natCast, add_zero]
  refine (norm_prod_pow_le x σ hb).trans (exp_le_exp.mpr ?_)
  linarith only [mul_rampDeg_le_depth e hh hi u]

/-- Sum the ramp estimate on the letter gates and their inverses. -/
theorem rate_positiveRamp [NumberField K] (N d : ℕ) [NeZero N] {r₀ W : ℝ} (hr₀ : 0 < r₀)
    (hW : 0 ≤ W) (hB : 0 ≤ B) (c₂ ρ : K) :
    Rate K (fun v σ => rampSlope v N d r₀ W (positiveEnvelope B x σ) (arcCentreBound N c₂ ρ v σ))
      (r₀⁻¹ * ((2 / N) * 1 + (4 * d / N) * (1 + log N)) + ∑ j, B j * (2 * height (x j)) +
        W * (2 * height c₂ + 2 * height ρ + 2 / N * 1)) :=
  rate_rampSlope N d hr₀ hW (rate_positiveEnvelope x hB) (rate_arcCentreBound N c₂ ρ)

/-- The full ramp price vanishes at the chosen odd prime for unit centres
and integral digit constants. -/
theorem positiveRamp_zero {p : Nat.Primes} {N : ℕ} (hN : ¬ p.val ∣ N) (d : ℕ) (r₀ W : ℝ)
    (B : J → ℝ) {c₂ ρ : K} (σ : K →+* completedAt (some p))
    (hx : ∀ j, ‖σ (x j)‖ ≤ 1) (h2 : ‖σ c₂‖ = 1) (hρ : ‖σ ρ‖ = 1) :
    rampSlope (some p) N d r₀ W (positiveEnvelope B x σ) (arcCentreBound N c₂ ρ (some p) σ) =
      0 := by
  rw [positiveEnvelope_zero x σ B hx, arcCentreBound_eq_zero N h2 hρ, rampSlope_eq_zero hN]

end
end SectionConjecture.LogBound.ArcGates
