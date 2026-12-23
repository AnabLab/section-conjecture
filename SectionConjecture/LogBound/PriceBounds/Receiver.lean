import SectionConjecture.LogBound.PriceBounds.Small

/-!
# The margin after specializing the arc

(23.3) and Supplement 5, Proposition 44. Restore the local
weight only after treating the extra slope and the fixed offsets.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales

variable {k q D T H G F C W : ℝ}

variable {B : Band} {a s : ℝ} {b j : ℕ}

/-- Before multiplication by the local weight. -/
def localBase (B : Band) (k s : ℝ) := k⁻¹ + ordinary B k / k ^ s

/-- At the finite place the growing powers have zero slope.
Only the ordinary height enters the cutoff. -/
theorem localRate (hk : 2 ≤ k) (ha : B.admits a s) :
    Rate k (ordinary B k) (localBase B k s) := by
  have h := ha.2.2
  have hp := B.positive
  unfold Band.δ at h
  have hh : 1 ≤ k := by linarith
  exact Rate.of_slope hh (by linarith : s ≤ 1) (ordinary_one B hh) le_rfl

/-- Restore the local weight after charging the offsets. -/
theorem tolerance_eq (B : Band) (k a s G : ℝ) :
    tolerance B k a s G = k ^ a * (charge G * localBase B k s) := by
  unfold tolerance localBound localBase ordinary
  ring

/-- The local weight is at least one. -/
theorem weight (hk : 2 ≤ k) (ha : B.admits a s) : 1 ≤ k ^ a := by
  have hh := B.gamma.1
  apply Real.one_le_rpow (by linarith)
  exact le_trans (by unfold Band.lower Band.upper; positivity) ha.1.1

/-- The tolerance pays for the relative rounding error. -/
theorem step (hk : 2 ≤ k) (hG : 1 ≤ G) (ha : B.admits a s) :
    k ^ a / k ≤ tolerance B k a s G := by
  have hp : 0 < k := by linarith
  have hc : 1 ≤ charge G := by unfold charge; nlinarith
  rw [tolerance_eq, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left (by positivity) hc).trans
      (mul_le_mul_of_nonneg_left (localRate hk ha).step (by positivity))) (by positivity)

/-- The zero slope at the arc parameter requires no comparison
of its prescribed depth with the sampling depth. -/
theorem slope (hk : 2 ≤ k) (hG : 1 ≤ G) (ha : B.admits a s)
    {v S : ℝ} (hS : 0 < S) (h : v = 0 ∨ Accepts G (localBase B k s) v S) :
    k ^ a * v ≤ tolerance B k a s G * S := by
  rcases h with rfl | h
  · rw [mul_zero]
    exact mul_nonneg (le_trans (by positivity) (step hk hG ha)) hS.le
  have hq : 0 ≤ localBase B k s := le_trans (by positivity) (localRate hk ha).step
  rw [tolerance_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right zero_le_one) (h.bound hG hq).2) (by positivity)

/-- Include the specialized pole cost with the same offset as
for the moving coefficients. No distribution hypothesis on the
specialized value is used. -/
theorem receiver (hk : 2 ≤ k) (ha : B.admits a s) (o : Orders k b j D T G)
    (hf : tick b * C ≤ k⁻¹ * signal k j)
    {V : ℝ} (hb : W ≤ C + G * (D * ordinary B k + Real.log (2 * D)))
    (hv : V ≤ G * ((1 + T) * k)) :
    k ^ a * tick b * (W + V) ≤ signal k j * tolerance B k a s G := by
  have hr := localRate hk ha
  have h := o.offset hk hr.one hr.step hr.height hf (add_le_add hb hv)
  rw [tolerance_eq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ k ^ a by positivity)).trans_eq (by ring)

end
end SectionConjecture.LogBound.PriceBounds
