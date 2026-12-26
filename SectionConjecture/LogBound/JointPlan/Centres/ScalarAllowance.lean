import SectionConjecture.LogBound.JointPlan.Centres.SampledConversion

/-!
# Exponential allowance for the sampled extension

Trrank 185–227. The point slots, cutoff and exponential constant
are fixed before the lift. A single exponential price then covers
the conversion at the common location for every admissible scale.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

noncomputable section

open Equations.Jet Coding OAI.NumberTheory.Transcendence.Groups

/-- The price is independent of the point, branch, ramp and jet order. -/
def allowanceConstant (σ : Type) [Finite σ] (R : ℕ) (C : ℝ) : ℝ :=
  slotConstant σ R + ((R * R + 1 : ℕ) : ℝ) * C

theorem allowance_bound (σ : Type) [Finite σ] (R : ℕ)
    {K C X : ℝ} (hx : 1 ≤ X) (hK : 0 ≤ K) (hk : K ≤ Real.exp (C * X)) :
    slotConstant σ R * K ^ (R * R + 1) ≤ Real.exp (allowanceConstant σ R C * X) := by
  have hc : 0 ≤ slotConstant σ R := zero_le_one.trans (le_max_left ..)
  rw [allowanceConstant, add_mul, Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul ?_ (pow_le_pow_left₀ hK hk _) (pow_nonneg hK _) (Real.exp_pos _).le
  exact (le_mul_of_one_le_right hc hx).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {a k : ℕ} {s C K : ℝ}

/-- Conversion at a retained arithmetic scale. The same `K` can bound
the clearing integer, the times and the coordinates. -/
theorem torusAt_allowance (p : Location A false) (τ : ℂˣ) (z : A.outputVariables.α → ℂˣ)
    (L : A.outputVariables.α → ℂ) (u j : A.outputVariables.α)
    (ha : 0 < a) (hp : p.inputScale = A.scales a)
    (haK : (a : ℝ) ≤ K) (ht : unitBound K τ) (hz : ∀ t, unitBound K (z t))
    (hj : 1 ≤ ‖(z j).val‖) (htime : ‖p.theta‖ ≤ K ∧ ‖p.theta⁻¹‖ ≤ K)
    (houtput : ∀ t, ‖L t‖ ≤ K) (hk : 2 ≤ k) (hs : 1 / 2 ≤ s)
    (hK : K ≤ Real.exp (C * (k : ℝ) ^ s)) :
    ∃ B : ℝ, Conversion (torusAt p τ z L u j) B ∧
      B ≤ Real.exp (allowanceConstant A.outputVariables.α R C * (k : ℝ) ^ s) := by
  have hx : 1 ≤ (k : ℝ) ^ s :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) (by linarith)
  exact ⟨_, torusAt_bound p τ z L u j ha hp haK ht hz hj htime houtput,
    allowance_bound _ _ hx ((Nat.cast_nonneg _).trans haK) hK⟩

end
end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
