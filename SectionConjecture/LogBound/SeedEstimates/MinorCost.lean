import SectionConjecture.LogBound.SeedEstimates.FamilyFrames

/-!
# Inverse cost from the lower bound on a graded minor

On the punctured sampling circle the selected determinant can lose
a fixed power of the radius. Its reciprocal still belongs to the
same cost class as the reciprocal of the sampling parameter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard

/-- A fixed positive lower coefficient and a fixed vanishing order
suffice for the two scalar hypotheses of the graded splitting test. -/
theorem minor_cost {c : ℝ} (hc : 0 < c) (b : ℕ) :
    ∀ᵂ M, ∀ [Arith M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ z x : ★ℂ, z ≠ 0 → Holds p z⁻¹ → ☆(c * ‖z‖ ^ b ≤ ‖x‖) →
        x ≠ 0 ∧ Holds p x⁻¹ := by
  eventually M =>
  intro _ p _ low z x hz hzi hx
  have hp : 0 ≤ (☆(c⁻¹) : ★ℝ) := by
    transfer
    exact (inv_pos.mpr hc).le
  have hci := low hp (‡(limited_fixed c⁻¹))
  have hw := hzi.pow b
  rw [Holds, map_pow, abv_cnorm] at hw
  refine ⟨?_, Holds.of_le (MulTo.mul (p := p) (q := p) hp
    (pow_nonneg (ComplexAPI.cnorm_nonneg z⁻¹) b) hci hw) ?_⟩
  · transfer [hz, hx]
    exact norm_pos_iff.mp ((mul_pos hc (pow_pos (norm_pos_iff.mpr hz) b)).trans_le hx)
  · rw [abv_cnorm]
    unfold cnorm
    have hb := ‡(natCast_star b)
    transfer [hz, hx, hb]
    simp only [Nat.cast_id] at hb
    subst hb
    rw [norm_inv, norm_inv, inv_pow, ← mul_inv]
    exact inv_anti₀ (mul_pos hc (pow_pos (norm_pos_iff.mpr hz) _)) hx

end SectionConjecture.LogBound.SeedEstimates
