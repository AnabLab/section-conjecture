import SectionConjecture.LogBound.ArcGates.PositivePowers
import SectionConjecture.LogBound.ScalarGates.PureLog
import SectionConjecture.LogBound.Coding.SecondChange

/-!
# The factorial coordinate of the finite encoder

The auxiliary integer J is `g.H = (g.K!)^g.R`. In the arc steps its
root only occurs to nonnegative powers, at most R per unit of the
ramp numerator. In the pure logarithm 1 → J we charge a separate
offset even at the chosen prime. See pocode 148–188 and fxgrid 129–170.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open LocalEstimates.Facet ScalarGates

variable {K : Type} [Field K] {p : Nat.Primes} {N : ℕ} {g : EncodingParameters}
  {x : K} (hx : x ^ N = g.H)

include hx

/-- The digit root is integral at p, even for p ≤ K. -/
theorem factorial_integral (hN : N ≠ 0) (σ : K →+* completedAt (some p)) :
    ‖σ x‖ ≤ 1 := by
  apply (pow_le_one_iff_of_nonneg (norm_nonneg _) hN).mp
  rw [← norm_pow, ← map_pow, hx, map_natCast]
  have h := wild_nonneg (some p) g.H
  rw [wild, ite_eq_right (by simp), neg_nonneg, log_nonpos_iff (norm_nonneg _)] at h
  exact h

omit hx in
/-- The same bound on J used in the price of one correction. -/
theorem factorial_log (g : EncodingParameters) : log g.H ≤ g.R * g.K * log g.K := by
  have hfac := Nat.factorial_pos g.K
  rw [show g.H = g.K.factorial ^ g.R from rfl, Nat.cast_pow, log_pow, mul_assoc,
    ← log_pow (g.K : ℝ) g.K]
  have hle : (g.K.factorial : ℝ) ≤ (g.K : ℝ) ^ g.K := by
    exact_mod_cast Nat.factorial_le_pow g.K
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) hle) (Nat.cast_nonneg _)

/-- At ramp degree l/N the permitted exponent Rl gives the weight
NR in `rate_positiveRamp`. The radical order cancels exactly. -/
theorem factorial_ramp [CharZero K] [NumberField K] :
    N * (g.R : ℝ) * (2 * height x) ≤ 2 * g.R * (g.R * g.K * log g.K) := by
  have hh : 0 < g.H := pow_pos (Nat.factorial_pos _) _
  have h1 : 1 ≤ (g.H : ℝ) := by exact_mod_cast hh
  have he : N * height x = log g.H := by
    rw [← height_pow, hx, ← Int.cast_natCast, height_intCast, Int.norm_natCast, max_eq_right h1]
  rw [show N * (g.R : ℝ) * (2 * height x) = 2 * g.R * (N * height x) by ring, he]
  exact mul_le_mul_of_nonneg_left (factorial_log g) (by positivity)

/-- Local offset of the pure gate and, by symmetry, its inverse. -/
theorem factorial_pure (hN : ¬ p.val ∣ N) (σ : K →+* completedAt (some p)) (D : ℕ) :
    pureCost (some p) N D 0 (log ‖σ x‖) = (2 * D + 1) * |log ‖(g.H : completedAt (some p))‖| := by
  have he : (g.H : completedAt (some p)) = σ x ^ N := by
    rw [← map_pow, hx, map_natCast]
  simp [pureCost, transCost, projCost, infinity, wild_coprime hN, he, norm_pow, log_pow, abs_mul,
    mul_assoc]

/-- A bound independent of the prime, including primes dividing J. -/
theorem factorial_pure_le (hN : ¬ p.val ∣ N) (σ : K →+* completedAt (some p)) (D : ℕ) :
    pureCost (some p) N D 0 (log ‖σ x‖) ≤ (2 * D + 1) * (g.R * g.K * log g.K) := by
  rw [factorial_pure hx hN]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (factorial_log g)) (by positivity)
  have hsum := hasSum_abs_log_nat g.H
  have hs := hsum.summable.sum_le_tsum ({none, some p} : Finset (Option Nat.Primes))
    (fun v _ => abs_nonneg _)
  rw [hsum.tsum_eq] at hs
  simp only [Finset.sum_insert (by simp : none ∉ ({some p} : Finset (Option Nat.Primes))),
    Finset.sum_singleton] at hs
  change |log ‖(g.H : ℂ)‖| + _ ≤ _ at hs
  rw [Complex.norm_natCast, abs_of_nonneg (log_natCast_nonneg _)] at hs
  linarith

end
end SectionConjecture.LogBound.Coding
