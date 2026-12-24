import SectionConjecture.LogBound.OperandTests.Endpoints

/-!
# Summing the actual window errors

The step after Lemma 22.1 (`lem:compile5`) in §23.8. The RMS
estimate is over every window of a marking, followed by the
mean over markings. Keep the two operand estimates separate.
-/

namespace SectionConjecture.LogBound.WindowErrors

noncomputable section
open Flags Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {n r P : ℕ} [NeZero P] (e : Fin n ≃ Fin r × Fin P) {w : ℝ}

/-- A bound by the mean square error of the full arrays suffices.
There is no uniform per-window estimate in the hypotheses. -/
theorem sum (f : Fin n → ℝ) (d : Fin r → ℝ)
    (h : ∀ j, rms (fun i => f (e.symm (j, i))) ≤ d j)
    (hd : ∑ j, d j ^ 2 ≤ r * w ^ 2) : ∑ i, f i ^ 2 ≤ n * w ^ 2 := by
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hn : (n : ℝ) = P * (r : ℝ) := by
    have he := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin] at he
    rw [mul_comm]
    exact_mod_cast he
  rw [← Equiv.sum_comp e.symm (fun i => f i ^ 2), Fintype.sum_prod_type, hn, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hp.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := (Real.sqrt_le_iff.mp (h j)).2
  rw [meanSq, ← Finset.mul_sum] at hj
  exact (inv_mul_le_iff₀ hp).mp hj

/-- Projected errors for both operands in the same enumeration. -/
theorem close {Q : Operands.{1} n} {σ : ℝ} (a b : OperandTests.Points Q)
    (d₀ d₁ : Fin r → ℝ)
    (h₀ : ∀ j, rms (fun i =>
      dist (a.x (e.symm (j, i))) (b.x (e.symm (j, i)))) ≤ d₀ j)
    (h₁ : ∀ j, rms (fun i =>
      dist (a.y (e.symm (j, i))) (b.y (e.symm (j, i)))) ≤ d₁ j)
    (hd₀ : ∑ j, d₀ j ^ 2 ≤ r * (σ * Q.R) ^ 2)
    (hd₁ : ∑ j, d₁ j ^ 2 ≤ r * (σ * Q.R) ^ 2) : a.Close b σ :=
  ⟨sum e _ d₀ h₀ hd₀, sum e _ d₁ h₁ hd₁⟩

end
end SectionConjecture.LogBound.WindowErrors
