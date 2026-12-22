import SectionConjecture.LogBound.Scales.Stages

/-!
# Retaining the strict margins in (11.1)

The packet proportion ρ can tend to zero. The inequality absorbing
`log k` must hold even at the lower cutoff for ρ. We prove estimates
uniform in all admissible proportions and all points at the given scale.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Scales

noncomputable section

variable {K : ℕ → ℕ} {P : ℕ → Prop}

namespace Rounded

/-- Comparison of powers with a strict margin to absorb rounding. -/
theorem absorb {α : ℝ} (r : Rounded K α P) (hK : Tendsto K atTop atTop)
    {e β : ℝ} (hβ : 0 ≤ β) (he : e < α * β) :
    ∀ᶠ i in atTop, (K (r.index i) : ℝ) ^ e ≤ (r.k i : ℝ) ^ β := by
  have ht : Tendsto (fun i => (K (r.index i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hK.comp r.asc.tendsto_atTop)
  have hc := ((tendsto_rpow_atTop (sub_pos.mpr he)).comp ht).eventually_ge_atTop ((2 : ℝ) ^ β)
  filter_upwards [hc, r.ratio.eventually (le_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)),
    ht.eventually_gt_atTop 0] with i hi hr hx
  let X : ℝ := K (r.index i)
  change 0 < X at hx
  change (2 : ℝ) ^ β ≤ X ^ (α * β - e) at hi
  change 1 / (2 : ℝ) ≤ r.k i / X ^ α at hr
  rw [Real.rpow_sub hx, le_div_iff₀ (by positivity), Real.rpow_mul hx.le] at hi
  rw [le_div_iff₀ (by positivity), one_div, inv_mul_eq_div] at hr
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hr hβ)
  rw [Real.div_rpow (by positivity) (by norm_num), le_div_iff₀ (by positivity), mul_comm]
  exact hi

variable {b : Band} (r : Rounded K b.α P)

/-- The p-adic inequality in (11.1) (`eq:scaledbounds`). The original
approximation can already have lost a fixed γ/16 in its exponent. -/
theorem distance (i : ℕ) (hK : 1 ≤ K (r.index i)) {D : ℝ}
    (hd : D ≤ Real.exp (-((K (r.index i) : ℝ) ^ (1 - b.γ / 16)))) :
    D ≤ Real.exp (-((r.k i : ℝ) ^ (1 + b.γ / 8))) := by
  refine hd.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hg := b.gamma.1
  apply le_trans (Real.rpow_le_rpow (by positivity) (r.upper i) (by positivity))
  rw [← Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK)
  unfold Band.α
  nlinarith [sq_nonneg b.γ]

/-- The height inequality in (11.1). Here 1+H is the affine height
after the subpower factor for the change of coordinates. The estimate
is simultaneous over all possible covers and proportions at one scale. -/
theorem height (hK : Tendsto K atTop atTop) : ∀ᶠ i in atTop,
    ∀ ρ H : ℝ, 0 < ρ → 2 < (K (r.index i) : ℝ) ^ (1 - b.γ) * ρ →
      1 + H ≤ (K (r.index i) : ℝ) ^ (b.γ / 8) * ((K (r.index i) : ℝ) ^ (1 - b.γ) * ρ) →
      1 + H + Real.log (r.k i) ≤ ρ * (r.k i : ℝ) ^ b.α := by
  have ht : Tendsto (fun i => (K (r.index i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hK.comp r.asc.tendsto_atTop)
  let σ := b.γ / 8
  have hs : 0 < σ := div_pos b.gamma.1 (by norm_num)
  have he : σ + σ + (1 - b.γ) < b.α * b.α := by
    unfold σ Band.α
    nlinarith [b.gamma.1, sq_nonneg b.γ]
  have hlog := ht.eventually ((isLittleO_log_rpow_atTop hs).bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [r.absorb hK b.alpha_pos.le he, ht.eventually_ge_atTop 1, hlog,
    ((tendsto_rpow_atTop hs).comp ht).eventually_ge_atTop 2,
    r.increasing.tendsto_atTop.eventually_gt_atTop 0] with i hp hx hl h₂ hk
  intro ρ H hρ hlow hH
  let X : ℝ := K (r.index i)
  change 1 ≤ X at hx
  have hx' := zero_lt_one.trans_le hx
  change ‖Real.log X‖ ≤ 1 * ‖X ^ σ‖ at hl
  change 2 ≤ X ^ σ at h₂
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx'.le _),
    Real.norm_of_nonneg (Real.log_nonneg hx)] at hl
  have hkx : (r.k i : ℝ) ≤ X :=
    (r.upper i).trans ((Real.rpow_le_rpow_of_exponent_le hx
      (show b.α ≤ 1 by unfold Band.α; linarith [b.gamma.1])).trans_eq (Real.rpow_one _))
  have hl' := (Real.log_le_log (show (0 : ℝ) < r.k i by exact_mod_cast hk) hkx).trans hl
  let W := X ^ (1 - b.γ) * ρ
  have hw : 1 ≤ W := le_trans (by norm_num : (1 : ℝ) ≤ 2) hlow.le
  calc
    _ ≤ X ^ σ * W + X ^ σ * W := add_le_add hH
      (hl'.trans (le_mul_of_one_le_right (by positivity) hw))
    _ = 2 * (X ^ σ * W) := (two_mul _).symm
    _ ≤ X ^ σ * (X ^ σ * W) := mul_le_mul_of_nonneg_right h₂
      (mul_nonneg (by positivity) (zero_le_one.trans hw))
    _ = ρ * X ^ (σ + σ + (1 - b.γ)) := by
        rw [Real.rpow_add hx', Real.rpow_add hx']
        unfold W
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hρ.le

end Rounded
end
end SectionConjecture.LogBound.Scales
