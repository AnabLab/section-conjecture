import SectionConjecture.LogBound.MovingGates.ArcTail

/-!
# Exponential precision at the actual time

Trperiod 936–941 and 999–1007. The degree cutoff used here is
the quadratic one for the arc. The two shorter series in the
scalar tape have a different purpose and a different cutoff.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground.Rule

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Filter Finset Real

private theorem quadratic {r ε : ℝ} (hr : 0 < r) (hr' : r < 1) (hε : ε < 1) :
    ∀ᶠ k : ℝ in atTop, r ^ (⌊k ^ 2⌋₊ + 1) ≤ exp (-(k ^ (1 + ε))) := by
  have ha := neg_pos.mpr (log_neg hr hr')
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop (sub_pos.mpr hε)).eventually
    (eventually_ge_atTop (-log r)⁻¹)] with k hk h
  have h₁ : 1 ≤ k ^ (1 - ε) * -log r := (inv_le_iff_one_le_mul₀ ha).mp h
  have h₂ : k ^ (1 + ε) ≤ k ^ 2 * -log r := by
    calc
      _ ≤ k ^ (1 + ε) * (k ^ (1 - ε) * -log r) :=
        le_mul_of_one_le_right (by positivity) h₁
      _ = _ := by rw [← mul_assoc, ← rpow_add hk, show 1 + ε + (1 - ε) = 2 by ring, rpow_two]
  have h₃ : k ^ (1 + ε) ≤ (↑(⌊k ^ 2⌋₊ + 1 : ℕ) : ℝ) * -log r :=
    h₂.trans (mul_le_mul_of_nonneg_right (by push_cast; exact (Nat.lt_floor_add_one _).le) ha.le)
  rw [mul_neg] at h₃
  conv_lhs => rw [← exp_log hr, ← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith only [h₃])

variable {F : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)

/-- The error estimate holds simultaneously for all charts, all
parameters of the local tower and every entry. -/
theorem deep_tail {ε : ℝ} (hε : ε < 1) (hb : 0 < b) :
    ∀ᶠ k : ℝ in atTop, ∀ {S J : Type} [Fintype J] {a : ℕ} {A L : ℝ}
      (w : S → ℕ) (c : ℕ) (P : Chart φ S J a A L) (y : J → Small φ v U.t b)
      {z : S → completedAt v.base}, U.Values w c P y z → ∀ i,
      ‖z i - (PowerSeries.trunc (⌊k ^ 2⌋₊ + 1) (U.arc w c P y i)).eval₂
        (v.cHom.comp φ) ((v.cHom.comp φ) U.t)‖ ≤ exp (-(k ^ (1 + ε))) := by
  have hp := v.abv.pos ((map_ne_zero_iff _ φ.injective).mpr U.ne)
  filter_upwards [quadratic hp U.lt hε] with k hk
  intro S J _ a A L w c P y z hz i
  refine le_trans ?_ hk
  have h := U.arc_tail w c P y hz hb i ⌊k ^ 2⌋₊
  simpa only [PowerSeries.trunc_apply, Nat.Ico_zero_eq_range, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_monomial, map_sum, map_mul, map_pow, mul_comm] using h

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground.Rule
