import SectionConjecture.LogBound.RowTests.Parts

/-!
# From the fibrewise trace estimate to the internal charge

Lemma 22.4 (`lem:fixed5`) and §23.5. Retain the actual
reduced order in both factors of the mesh term. This is
prior to imposing the uniform bound at a given list depth.
-/

namespace SectionConjecture.LogBound.RowTests

noncomputable section

open RowCost Scales
variable {B : Band} {k u C D Z L : ℝ} {x : Input B k u}
  {A M H c K T : ℝ}

/-- The two terms in Lemma 22.4 fit the expression with the
actual mesh. This estimate uses no lower bound for the mesh
besides positivity. -/
theorem internal_le (hk : 1 ≤ k) (hM : 0 ≤ M) (hA : 0 ≤ A) (hc : 0 < c)
    (hH : 0 ≤ H) (hm : 1 ≤ x.m) (hK : K ≤ H * k) (hT : c * k ^ x.s ≤ T) :
    M * (A / T * (1 + max (K - Real.log x.m) 0 / (x.m : ℝ) ^ 2)) ≤
      M * (A / c * (1 + H)) * x.internal := by
  have hp := zero_lt_one.trans_le hk
  have hm' : (1 : ℝ) ≤ x.m := by exact_mod_cast hm
  have h₁ : 0 ≤ Real.log x.m := Real.log_nonneg hm'
  have h₂ : max (K - Real.log x.m) 0 ≤ H * k :=
    max_le ((sub_le_self _ h₁).trans hK) (by positivity)
  have h₃ : 0 < c * k ^ x.s := by positivity
  have h₄ : 1 + H * k / (x.m : ℝ) ^ 2 ≤
      (1 + H) * (1 + k / (x.m : ℝ) ^ 2) := by
    rw [mul_div_assoc]
    linarith [show 0 ≤ k / (x.m : ℝ) ^ 2 by positivity]
  calc
    _ ≤ M * (A / (c * k ^ x.s) * (1 + H * k / (x.m : ℝ) ^ 2)) := by gcongr
    _ ≤ M * (A / (c * k ^ x.s) * ((1 + H) * (1 + k / (x.m : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ (by positivity)) hM
    _ = _ := by
      rw [Input.internal, Real.rpow_neg hp.le, Real.rpow_sub hp (1 : ℝ), Real.rpow_one]
      ring

/-- The working event may affect the distribution of the division
point. Its fixed cost is charged *after* the full trace calculation. -/
theorem Estimate.trace (hk : 1 ≤ k) (hM : 0 ≤ M) (hA : 0 ≤ A) (hc : 0 < c)
    (hH : 0 ≤ H) (hm : 1 ≤ x.m) (hK : K ≤ H * k) (hT : c * k ^ x.s ≤ T)
    (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hL : L ≤ D)
    (hG : D * Z * (M * (A / c * (1 + H))) ≤ factor B k u C) :
    Estimate x C L (Z * (M * (A / T * (1 + max (K - Real.log x.m) 0 / (x.m : ℝ) ^ 2)))) := by
  have hp := zero_lt_one.trans_le hk
  refine ⟨.trace, D, hD, by simpa only [density, mul_one] using hL, ?_⟩
  rw [← mul_assoc, part]
  exact (mul_le_mul_of_nonneg_left (internal_le hk hM hA hc hH hm hK hT)
    (mul_nonneg hD hZ)).trans ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right hG (by unfold Input.internal; positivity)))

end
end SectionConjecture.LogBound.RowTests
