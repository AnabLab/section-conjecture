import SectionConjecture.LogBound.Scales.Range

/-!
# Uniform subexponential cost of the ordinary inverse

In §17.3 the orders are fixed before the scale. Use the
lower endpoint of (12.2) for the comparison to the logarithmic
radius.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open Filter Topology Scales

/-- A uniform version of the ordinary inverse estimate. The
threshold in k works for every admissible pair of exponents.
The constant may include any of the fixed matrix sizes. -/
theorem negligible (B : Band) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, ∀ a s : ℝ, B.admits a s →
      D * Real.exp (2 * k ^ (B.α + 10 * B.upper)) ≤ Real.exp (ε * k ^ s) := by
  let u := B.α + 10 * B.upper
  let v := 1 - B.δ
  have hu : 0 ≤ u := by
    unfold u Band.α Band.upper
    linarith [B.gamma.2]
  have hd : 0 < v - u := by
    unfold v u Band.δ Band.α Band.upper
    linarith [B.small, B.gamma.1]
  have ht : Tendsto (fun x : ℝ => (max D 0 + 2) * x ^ (-(v - u))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hd).const_mul (max D 0 + 2)
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_lt_const hε] with k hk h
  intro a s ha
  have hp := zero_lt_one.trans_le hk
  have hs : (max D 0 + 2) * k ^ u ≤ ε * k ^ v := by
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hp v), mul_div_assoc, ← Real.rpow_sub hp,
      ← neg_sub v u]
    exact h.le
  have hb : D ≤ Real.exp (max D 0) :=
    (le_max_left _ _).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc
    _ ≤ Real.exp (max D 0) * Real.exp (2 * k ^ u) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ ≤ Real.exp (ε * k ^ s) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hk ha.2.1) hε.le))
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (le_max_right _ _)
        (Real.one_le_rpow hk hu)) le_rfl

end
end SectionConjecture.LogBound.MarkedPivots
