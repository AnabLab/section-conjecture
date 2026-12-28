import SectionConjecture.LogBound.PriceBounds.Rates
import SectionConjecture.LogBound.TorusExpansion.SampleTime
import OAI.NumberTheory.Transcendence.Arith.Exponent.Basic

/-!
# A common radius and error for the two time corrections

The time exponent can approach the lower end of the retained band.
Shrink by an exponential at three quarters of that lower exponent.
Multiplying its logarithmic depth by the ramp length still saves a
power above one. This pays for both the divided equation and all
coefficients of the fixed finite jet at the moving centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open Filter Topology Real Scales PriceBounds
open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux

/-- Fraction of the original radius used before translating the expansion. -/
def playbackShrink (B : Band) (k : ℝ) := exp (-(k ^ (3 * B.lower / 4)))

/-- Coefficient tolerance after translating through a fixed number of orders. -/
def playbackError (B : Band) (k : ℝ) := exp (-(k ^ (1 + B.lower / 5)))

private theorem lower_range (B : Band) : 0 < B.lower ∧ B.lower < 1 := by
  unfold Band.lower Band.upper
  constructor <;> linarith [B.gamma.1, B.gamma.2]

/-- The square of the shrinking factor is a common translation radius
for every admissible sample, independently of the orders and angles. -/
theorem eventually_playback_radius (B : Band) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ k : ℝ in atTop, ∀ {a s : ℝ}, B.admits a s →
      ∀ {J : Type} (e : J → ℕ+) (S : J → ℝ) (θ : J → Circle) (t : J),
        c * k ^ a ≤ S t →
        let v := playbackShrink B k
        0 < v ∧ v < 1 ∧ 0 < v ^ 2 ∧
          ‖tint e S θ t ^ (e t : ℕ)‖ + v ^ 2 ≤ 1 / 2 * (v * r) := by
  have lo := (lower_range B).1
  have lim : Tendsto (playbackShrink B) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop (show 0 < 3 * B.lower / 4 by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ), lim.eventually (gt_mem_nhds one_pos),
    lim.eventually (gt_mem_nhds (show 0 < r / 4 by positivity)),
    eventually_mul_rpow_lt_mul_rpow (show 3 * B.lower / 4 < B.lower by linarith) 2 hc]
    with k hk one small cost
  intro a s adm J e S θ t ht v
  have pos : 0 < v := exp_pos _
  have le : 2 * k ^ (3 * B.lower / 4) ≤ S t :=
    cost.le.trans ((mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hk adm.1.1) hc.le).trans ht)
  have bound : ‖tint e S θ t ^ (e t : ℕ)‖ ≤ v ^ 2 := by
    dsimp only [v, playbackShrink]
    rw [norm_tint_time, sq, ← exp_add]
    exact exp_le_exp.mpr (by linarith only [le])
  refine ⟨pos, one, pow_pos pos _, ?_⟩
  have h : v < r / 4 := small
  linarith only [bound, mul_lt_mul_of_pos_left h pos]

private theorem truncation_depth (B : Band) {k : ℝ} (hk : 1 ≤ k) :
    playbackShrink B k ^ (⌊ramp B k⌋₊ + 1) ≤ exp (-(k ^ (1 + B.lower / 4))) := by
  have pos : 0 < k := zero_lt_one.trans_le hk
  rw [playbackShrink, ← exp_nat_mul, mul_neg, exp_le_exp, neg_le_neg_iff]
  rw [show 1 + B.lower / 4 = 1 - B.lower / 2 + 3 * B.lower / 4 by ring, rpow_add pos]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one (ramp B k)).le

/-- Both time corrections fit one tolerance. The coefficient height
and the multiplier introduced by division may each grow as fast as
the exponential of the scale. -/
theorem eventually_playback_error (B : Band) (R : ℕ) :
    ∀ᶠ k : ℝ in atTop, ∀ {M P : ℝ}, 0 ≤ M → M ≤ exp k → P ≤ exp k →
      ∀ i : ℕ, i < R →
        let v := playbackShrink B k
        let tail := M * v ^ (⌊ramp B k⌋₊ + 1) * 2
        tail ≤ playbackError B k * (v ^ 2) ^ i ∧
          P * tail ≤ playbackError B k * (v ^ 2) ^ i := by
  obtain ⟨lo, hi⟩ := lower_range B
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_mul_rpow_lt (show 3 * B.lower / 4 < 1 by linarith) (2 * R),
    eventually_mul_rpow_lt (show 1 + B.lower / 5 < 1 + B.lower / 4 by linarith) 5]
    with k hk jet depth
  intro M P hM hm hp i hiR v tail
  have pos : 0 < k := zero_lt_one.trans_le hk
  have hv : 0 < v := exp_pos _
  have nonneg : 0 ≤ tail := by unfold tail; positivity
  have le : 2 ≤ exp k := (by linarith : (2 : ℝ) ≤ k + 1).trans (add_one_le_exp k)
  have small : tail ≤ exp k * exp (-(k ^ (1 + B.lower / 4))) * exp k :=
    mul_le_mul (mul_le_mul hm (truncation_depth B hk) (pow_nonneg hv.le _) (exp_pos _).le)
      le (by norm_num) (by positivity)
  have hjet : 2 * (i : ℝ) * k ^ (3 * B.lower / 4) ≤ k := by
    rw [rpow_one] at jet
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hiR.le) (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans jet.le
  have linear : k ≤ k ^ (1 + B.lower / 5) := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hk (show 1 ≤ 1 + B.lower / 5 by linarith)
  have all : exp k * tail ≤ playbackError B k * (v ^ 2) ^ i := by
    refine (mul_le_mul_of_nonneg_left small (exp_pos k).le).trans ?_
    dsimp only [v, playbackShrink, playbackError]
    rw [← exp_add, ← exp_add, ← exp_add, sq, ← exp_add, ← exp_nat_mul,
      ← exp_add, exp_le_exp]
    linarith only [linear, depth, hjet]
  exact ⟨(le_mul_of_one_le_left nonneg (by linarith only [le])).trans all,
    (mul_le_mul_of_nonneg_right hp nonneg).trans all⟩

end SectionConjecture.LogBound.TorusExpansion
