import SectionConjecture.LogBound.Coding.JetNormalization
import SectionConjecture.LogBound.Coding.FactorialCost

/-!
# Log price of the common factorial germ

Pocode 158–176 and Proof-UniversalPrices §3. In ordinary jets pay
for R! and the full polynomial (J + δ)^R. Even its coefficient
norm fits the stated exponent 5 a₊. The inverse estimate in
`Base.conversion` is independent of J.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open Filter Real Scales Equations.Jet JointPlan.Centres
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters

namespace code

variable (B : Band) (e : Bool) (r R : ℕ) {k : ℝ}

/-- The full log coefficient cost, including the constant factorial. -/
theorem factorial_price :
    ∀ᶠ k : ℝ in atTop,
      let g := code B e r R k
      (R.factorial : ℝ) * (1 + (g.H : ℝ)) ^ R ≤ exp (k ^ (5 * B.upper)) := by
  let C : ℝ := 1 + R + 10 * R * R
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (R.factorial : ℝ),
    log_margin B C] with k hk hf hm
  intro g
  have hk1 : 1 ≤ k := by linarith
  have hu := upper_pos B
  have hl := log_nonneg hk1
  have hp := one_le_rpow hk1 (by positivity : 0 ≤ 4 * B.upper)
  have hfac := Nat.factorial_pos R
  have hH : 0 < g.H := pow_pos (Nat.factorial_pos _) _
  have hh : 1 ≤ (g.H : ℝ) := by exact_mod_cast hH
  have h1 : log (1 + (g.H : ℝ)) ≤ log k + log g.H := by
    rw [← log_mul (by linarith) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hk (zero_le_one.trans hh)
    exact log_le_log (by positivity) (by linarith only [hh, hmul])
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul (cutoff_le B e r R hk1)
    (log_cutoff_le B e r R hk) (log_natCast_nonneg _) (by positivity))
    (Nat.cast_nonneg (α := ℝ) R)
  have h3 : log g.H ≤ R * (2 * k ^ (4 * B.upper) * (5 * log k)) := by
    refine (factorial_log g).trans ?_
    rw [mul_assoc]
    exact h2
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity), log_pow]
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h3))
    (Nat.cast_nonneg (α := ℝ) R)
  have h5 := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + R) hl)
  refine le_trans ?_ hm
  unfold C
  linarith only [log_le_log (by positivity) hf, h4, h5]

end code

namespace OutputJets

/-- The ramp estimate in the actual jet algebra, at the common cutoff.
Only the value of the ramp itself enters the remaining bounds. -/
theorem conversion_at_band (B : Band) (e : Bool) (r R : ℕ) :
    ∀ᶠ k : ℝ in atTop, ∀ {V : FI} {D : ℕ} {z : output V → ℂ}
      (b : Base D (code B e r R k).H z) {C : ℝ},
      exp (k ^ (5 * B.upper)) * (1 + ‖z (.inr 2)‖) ≤ C →
      (∀ i : Fin R, JetUnit.inversePrice (i.val + 1) (z (.inr 2)) * (R : ℝ) ^ R ≤ C) →
      ∀ i : Fin R, JetBound C (b.unit R (i.val + 1)).val ∧
        JetBound C (b.unit R (i.val + 1))⁻¹.val := by
  filter_upwards [code.factorial_price B e r R] with k h
  intro V D z b C h₁ h₂
  refine b.conversion ?_ h₂
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans h₁

end OutputJets
end
end SectionConjecture.LogBound.Coding
