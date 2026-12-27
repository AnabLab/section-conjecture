import SectionConjecture.LogBound.ScalarGates.TimeCost
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Delta

/-!
# Taylor offsets of the three pure transports
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith ScalarGates

variable {L K : Type} [Field K] [NumberField K]

private theorem taylor_log_two (D : ℕ) : (D : ℝ) * Real.log 2 ≤ D := by
  apply mul_le_of_le_one_right (Nat.cast_nonneg D)
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
    Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)

/-- The offset of a constant pure transport is linear in Taylor order and in the height
allowance for its centres. See trchoice 35–99 and addendum, Proposition 44. -/
theorem pureBudget_offset_le (e : L → ℕ+) (N D : ℕ) [NeZero N] (a b : Kˣ) {k : ℝ}
    (hk : 2 ≤ k) (hN : Real.log N ≤ k)
    (ha : (N : ℝ) * height (a : K) ≤ k) (hb : (N : ℝ) * height (b : K) ≤ k) :
    (pureBudget K e N D a b).offset ≤ 64 * ((1 + (D : ℝ)) * k) := by
  refine (rate_pureCost (N := N) K D a b).total.trans ?_
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hDk := mul_le_mul_of_nonneg_left hk hD
  have hscale : 0 ≤ (D : ℝ) * k := mul_nonneg hD (by linarith only [hk])
  have hlog : 1 + Real.log N ≤ 2 * k := by linarith only [hk, hN]
  have hcentres : (N : ℝ) * (2 * height (a : K) + 2 * height (b : K)) ≤ 4 * k := calc
    _ = 2 * ((N : ℝ) * height (a : K)) + 2 * ((N : ℝ) * height (b : K)) := by ring
    _ ≤ _ := by linarith only [ha, hb]
  have hwild := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 + 4 * (D : ℝ))
  have hheight := mul_le_mul_of_nonneg_left hcentres (by positivity : 0 ≤ 2 * (D : ℝ) + 1)
  linarith only [hwild, hheight, hN, hk, hD, hDk, hscale, taylor_log_two D]

/-- At the middle centre, the height of the actual centre value controls the offset.
See trchoice 65–85 and addendum, Proposition 44. -/
theorem pureMidBudget_offset_le [DecidableEq L] (e : L → ℕ+) (N D : ℕ) (t : L) (θ ρ : K)
    {k : ℝ} (hk : 2 ≤ k) (hN : Real.log N ≤ k) (hρ : height (ρ ^ N) ≤ k) :
    (pureMidBudget K e N D t θ ρ).offset ≤ 64 * ((1 + (D : ℝ)) * k) := by
  refine (rate_pureMidBudget_b e N D t θ ρ).total.trans ?_
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hDk := mul_le_mul_of_nonneg_left hk hD
  have hscale : 0 ≤ (D : ℝ) * k := mul_nonneg hD (by linarith only [hk])
  have hlog : 1 + Real.log N ≤ 2 * k := by linarith only [hk, hN]
  have hcentre : 2 * height (ρ ^ N) ≤ 2 * k := by linarith only [hρ]
  have hwild := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 + 20 * (D : ℝ))
  have hheight := mul_le_mul_of_nonneg_left hcentre (by positivity : 0 ≤ 1 + 2 * (D : ℝ))
  linarith only [hwild, hheight, hN, hk, hD, hDk, hscale, taylor_log_two D]

/-- A pure step to or from the variable centre has the same Taylor-scale offset bound
when its normalized exponent and logarithmic root order fit the scale. See trchoice 65–85
and addendum, Proposition 44. -/
theorem pureVarBudget_offset_le [DecidableEq L] (e : L → ℕ+) (N D : ℕ) (c : Kˣ) (a : L)
    (j : ℤ) (hj : 0 ≤ j) {k : ℝ} (hk : 2 ≤ k)
    (hN : Real.log N ≤ k) (he : Real.log (e a : ℕ) ≤ k)
    (hc : (N : ℝ) * height (c : K) ≤ k) (hexp : |(N * j : ℝ)| / (e a : ℕ) ≤ k) :
    (pureVarBudget K e N D c a j hj).offset ≤ 64 * ((1 + (D : ℝ)) * k) := by
  refine (rate_pureVarCost K N D (e a) j c).total.trans ?_
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hDk := mul_le_mul_of_nonneg_left hk hD
  have hscale : 0 ≤ (D : ℝ) * k := mul_nonneg hD (by linarith only [hk])
  have hlogN : 1 + Real.log N ≤ 2 * k := by linarith only [hk, hN]
  have hloge : 1 + Real.log (e a : ℕ) ≤ 2 * k := by linarith only [hk, he]
  have hcentre : (N : ℝ) * (2 * height (c : K)) ≤ 2 * k := calc
    _ = 2 * ((N : ℝ) * height (c : K)) := by ring
    _ ≤ _ := by linarith only [hc]
  have hwild := mul_le_mul_of_nonneg_left hlogN (by positivity : 0 ≤ 2 + 2 * (D : ℝ))
  have hroot := mul_le_mul_of_nonneg_left hloge (by positivity : 0 ≤ 2 * (D : ℝ))
  have hheight := mul_le_mul_of_nonneg_left hcentre (by positivity : 0 ≤ 2 * (D : ℝ) + 1)
  linarith only [hwild, hroot, hheight, hN, hexp, hk, hD, hDk, hscale, taylor_log_two D]

end SectionConjecture.LogBound.OperandCosts
