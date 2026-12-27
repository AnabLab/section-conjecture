import SectionConjecture.LogBound.SeedEstimates.FamilyFrames

/-!
# The two bounds at the sampling radius

A sample of radius exp(−S) lies strictly inside every fixed disk. Its
inverse belongs to the polynomial cost class at exp(S).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard

theorem sampled_bounds [M : World] [Arith M] {S : ★ℝ} {z : ★ℂ}
    (h : Huge S) (hz : cnorm z = sExp (-S)) :
    z ≠ 0 ∧ InSmallDisc Limited z ∧ Holds (Poly (sExp S)) z⁻¹ := by
  refine ⟨fun he => ?_, ?_, ?_⟩
  · rw [he, ComplexAPI.cnorm_zero] at hz
    exact (RealAPI.exp_pos _).ne hz
  · rw [InSmallDisc, Holds, abv_cnorm, hz, RealAPI.exp_neg]
    exact mist_inv h.exp.nonneg h.exp.not_limited
  · rw [Holds, abv_cnorm, ComplexAPI.cnorm_inv, hz, RealAPI.exp_neg, inv_inv]
    exact h.exp.cost.poly

end SectionConjecture.LogBound.SeedEstimates
