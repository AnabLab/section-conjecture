import SectionConjecture.LogBound.RowTests.Height
import SectionConjecture.LogBound.RowTests.Parts
import SectionConjecture.LogBound.RowMean.Event

/-!
# The ordinary minor event in the row budget

Section 17.3 (`sec:ordinary6`) and §23.8. The estimate
concerns the common center at infinity. Use (11.1) and
ρ ≤ 1 before charging the fixed conditioning factor.
-/

namespace SectionConjecture.LogBound.RowTests

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith MeasureTheory
open scoped EmbeddingLaw Real
open VolumeComparison Scales RowCost

variable {K : Type} [Field K] [NumberField K]

variable {ι : Type} [Fintype ι] (z : ι → K) {B : Band} {k u P C L D : ℝ}
  {x : Input B k u}

/-- An indicator suffices for all the bad ordinary minors at a
given embedding. The scale exponent is independent of the list. -/
theorem minors (hk : 1 ≤ k) (hρ : x.ρ ≤ 1) (hp : 0 ≤ P)
    (hh : ∑ i, Arith.height (z i) ≤ P * k ^ (B.τ₁ / 2) * x.H) :
    Fund (sky K none)
      ((ordinary z (k ^ (B.α + 10 * B.upper)))ᶜ.indicator fun _ => (1 : ℝ))
      (2 * P * k ^ (-9 * B.upper)) := by
  have : IsProbabilityMeasure (sky K none) := instIsProbabilityMeasureRingHomCompletedAtSky none
  have ht := zero_lt_one.trans_le hk
  have hr : 0 < k ^ (B.α + 10 * B.upper) := by positivity
  have hu : 0 < B.upper := div_pos B.gamma.1 (by norm_num)
  have hb : x.H ≤ k ^ B.α :=
    ((div_le_iff₀ x.positive).mp x.approximation).trans
      (mul_le_of_le_one_right (by positivity) hρ)
  have hm := (Set.toFinite (ordinary z (k ^ (B.α + 10 * B.upper)))ᶜ).measurableSet
  refine ⟨.of_forall (Set.indicator_nonneg fun _ _ => zero_le_one),
    (integrable_const _).indicator hm, ?_⟩
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  refine (ordinary_mass z hr).trans ?_
  calc
    _ ≤ 2 * (P * k ^ (B.τ₁ / 2) * k ^ B.α) / k ^ (B.α + 10 * B.upper) := by
      apply div_le_div_of_nonneg_right _ hr.le
      exact mul_le_mul_of_nonneg_left
        (hh.trans (mul_le_mul_of_nonneg_left hb (by positivity))) (by norm_num)
    _ = 2 * P * k ^ (B.τ₁ / 2 + B.α - (B.α + 10 * B.upper)) := by
      rw [Real.rpow_sub ht, Real.rpow_add ht (B.τ₁ / 2)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hk
      unfold Band.τ₁ Band.lower
      linarith

/-- A fixed loss suffices for the working event at infinity. -/
theorem Estimate.minor (hk : 1 ≤ k) (hD : 0 ≤ D) (hL : L ≤ D)
    (hP : D * (2 * P) ≤ factor B k u C) :
    Estimate x C L (2 * P * k ^ (-9 * B.upper)) := by
  have hp := zero_lt_one.trans_le hk
  refine ⟨.minor, D, hD, by simpa only [density, mul_one] using hL, ?_⟩
  rw [part, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hP (by positivity)

end
end SectionConjecture.LogBound.RowTests
