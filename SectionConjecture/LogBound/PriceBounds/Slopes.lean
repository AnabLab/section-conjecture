import SectionConjecture.LogBound.PriceBounds.Offsets

/-!
# Slopes at the original or reindexed depths

§23.5 and Supplement 1, Proposition 4. The allowance uses
only each variable's own depth. It is unchanged by the root
substitution in the reindexed row.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales

variable {k q D T H G F C W : ℝ}

variable {v S X Y : ℝ}

/-- A slope majorized by G times X, at depth at least Y / G.
The extra 1 is the archimedean cost of convolution. -/
structure Axis (G X Y v S : ℝ) : Prop where
  pos : 0 < Y
  slope : v + 1 ≤ G * X
  depth : Y ≤ G * S

/-- The ratio X / Y is one summand of the desired bound. -/
def Accepts (G q v S : ℝ) := ∃ X Y, Axis G X Y v S ∧ X / Y ≤ q

/-- Taking a finer root mesh divides exponents and multiplies
depth and slope by the same factor. The archimedean allowance
still costs only one, including when the new slope is zero. -/
theorem Accepts.reindex (h : Accepts G q v S) {m v' : ℝ}
    (hm : 1 ≤ m) (hv : v' ≤ m * v) : Accepts G q v' (m * S) := by
  obtain ⟨X, Y, a, hq⟩ := h
  have hp : 0 < m := by linarith
  have hY := a.pos
  refine ⟨m * X, m * Y, ⟨mul_pos hp hY, ?_, ?_⟩, ?_⟩
  · calc
      _ ≤ m * (v + 1) := by linarith
      _ ≤ m * (G * X) := mul_le_mul_of_nonneg_left a.slope hp.le
      _ = _ := by ring
  · exact (mul_le_mul_of_nonneg_left a.depth hp.le).trans_eq (by ring)
  · rwa [mul_div_mul_left _ _ hp.ne']

/-- The estimated ratio controls the cost after division by
the actual depth. -/
theorem Accepts.bound (h : Accepts G q v S) (hg : 1 ≤ G) (hq : 0 ≤ q) :
    0 < S ∧ v + 1 ≤ charge G * q * S := by
  obtain ⟨X, Y, a, hxy⟩ := h
  have hp : 0 < G := by linarith
  have hS : 0 < S := pos_of_mul_pos_right (a.pos.trans_le a.depth) hp.le
  have hh := (div_le_iff₀ a.pos).mp hxy
  refine ⟨hS, a.slope.trans ?_⟩
  calc
    _ ≤ G * (q * (G * S)) :=
      mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left a.depth hq)) hp.le
    _ = G ^ 2 * q * S := by ring
    _ ≤ charge G * q * S := by
      have h : G ^ 2 ≤ charge G := le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 9)
      gcongr

/-- The two scalar inequalities used to pay the offsets. -/
structure Rate (k H q : ℝ) : Prop where
  one : 1 ≤ H
  step : k⁻¹ ≤ q
  height : H / k ≤ q

/-- At the common depth the same majorant pays for height,
scalar transport and the inverse scale. -/
theorem Rate.of_slope {s : ℝ} (hk : 1 ≤ k) (hs : s ≤ 1) (hh : 1 ≤ H)
    (h : k⁻¹ + H / k ^ s ≤ q) : Rate k H q := by
  have hp := zero_lt_one.trans_le hk
  have hn := zero_lt_one.trans_le hh
  have he : k ^ s ≤ k :=
    (Real.rpow_le_rpow_of_exponent_le hk hs).trans_eq (Real.rpow_one _)
  exact ⟨hh, (le_add_of_nonneg_right (by positivity)).trans h,
    (div_le_div_of_nonneg_left hn.le (by positivity) he).trans
      ((le_add_of_nonneg_left (by positivity)).trans h)⟩

end
end SectionConjecture.LogBound.PriceBounds
