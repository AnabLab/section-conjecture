import SectionConjecture.LogBound.TargetAccuracy.Replace
import SectionConjecture.LogBound.TargetAccuracy.Squares

/-!
# Realization at a precision independent of the program

Appendix A (`eq:realucal`) and Lemma 17.1 (`lem:table`).
Fix the precision from a bound on the geometric measurements and
the slack in the second approximation allowance. The length and
price scale of each sample, the program, and its private phase can
all be chosen afterwards.
-/

namespace SectionConjecture.LogBound.TargetAccuracy

noncomputable section
open Flags Volume OperandTests Construction
open OAI.NumberTheory.Transcendence.Schanuel
open CAT ShiftedLattice
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {n d : ℕ} {C : ComplexList d} {w : UnitAddTorus (Fin d)}
    {Q : Operands.{1} n} {σ β ρ : ℝ}

/-- Compute the available raw budget from the two signal-normalized
RMS estimates. -/
theorem raw {B e : ℝ} (h : e * (e + 2 * B) ≤ ρ ^ 2)
    (t : OperandTests.Points Q) (D : Fin n → ℝ)
    (hB : rms D ≤ B) (he : rms (t.distances - D) ≤ e) :
    ∑ i, |dist (t.x i) (t.y i) ^ 2 - (D i * Q.R) ^ 2| ≤ n * (ρ * Q.R) ^ 2 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Q.pos
  obtain ⟨hb, hd⟩ := Real.sqrt_le_iff.mp hB
  obtain ⟨he₀, hx⟩ := Real.sqrt_le_iff.mp he
  rw [meanSq, ← Finset.mul_sum, inv_mul_le_iff₀ hn] at hd hx
  have h₁ := squares t.distances D hb he₀ hd hx
  calc
    _ = (∑ i, |t.distances i ^ 2 - D i ^ 2|) * Q.R ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ht : t.distances i * Q.R = dist (t.x i) (t.y i) := div_mul_cancel₀ _ Q.positive.ne'
      rw [← ht, mul_pow, mul_pow, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg Q.R)]
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left h hn.le))
        (sq_nonneg _)

/-- The tolerance can precede every choice in the replica. The
replacement preserves the analytic tests and leaves the realized
pair within the unused part of the allowance. -/
theorem tolerance {B : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ β) (hs : β < σ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {n d : ℕ} {Q : Operands.{1} n} [∀ i, CAT.Space (Q.X i)]
      {C : ComplexList d} {w : UnitAddTorus (Fin d)}
      (a b t : OperandTests.Points Q) (D : Fin n → ℝ), (∀ i, 0 ≤ D i) →
      rms D ≤ B → a.Close b β → b.Targets t C w σ → rms (t.distances - D) ≤ e →
      ∃ b' t' : OperandTests.Points Q, a.Close b' σ ∧ b'.Targets t' C w σ ∧
        (∀ i, dist (t'.x i) (t'.y i) = D i * Q.R) ∧ t.Close t' (σ - β) := by
  have hp := sub_pos.mpr hs
  obtain ⟨e, he, h⟩ := precision hB hp
  refine ⟨e, he, ?_⟩
  intro n d Q _ C w a b t D hD hu h₁ h₂ hx
  obtain ⟨b', t', h₁', h₂', hD', _, hc⟩ := replace a b t hb hp.le (add_sub_cancel _ _).le
    h₁ h₂ (fun i => D i * Q.R) (fun i => mul_nonneg (hD i) Q.positive.le) (raw h t D hu hx)
  exact ⟨b', t', h₁', h₂', hD', hc⟩

end
end SectionConjecture.LogBound.TargetAccuracy
