import SectionConjecture.LogBound.OperandTests.Endpoints

/-!
# Paying the extra movement in mean square

Section 23.8. Keep the phase test and its weights unchanged.
Pay for the additional movement on the full list of arithmetic
comparisons. The only lower bound on an error is zero.
-/

namespace SectionConjecture.LogBound.TargetAccuracy

noncomputable section
open Flags Volume OperandTests Construction
open OAI.NumberTheory.Transcendence.Schanuel
open CAT ShiftedLattice
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {n d : ℕ} {C : ComplexList d} {w : UnitAddTorus (Fin d)}
    {Q : Operands.{1} n} {σ β ρ : ℝ}

/-- Reuse a private phase test when every window error only decreases. -/
theorem inherit_test {u v : Fin n → ℝ} (h : Listed C w σ v)
    (h₀ : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i) : Listed C w σ u := by
  rcases h with h | ⟨j, hj, t, ht⟩
  · subst v
    exact Or.inl (funext fun i => le_antisymm (hv i) (h₀ i))
  · exact Or.inr ⟨j, hj, t, fun i => (pow_le_pow_left₀ (h₀ i) (hv i) 2).trans (ht i)⟩

/-- The extra RMS cost is additive, even when a few windows
account for all of the correction. -/
theorem pay {u v z : Fin n → ℝ} (hn : 0 < n) (hb : 0 ≤ β) (hr : 0 ≤ ρ)
    (hs : β + ρ ≤ σ) (h₀ : ∀ i, 0 ≤ z i) (hz : ∀ i, z i ≤ u i + v i)
    (hu : ∑ i, u i ^ 2 ≤ n * β ^ 2) (hv : ∑ i, v i ^ 2 ≤ n * ρ ^ 2) :
    ∑ i, z i ^ 2 ≤ n * σ ^ 2 := by
  have h : (0 : ℝ) < n := by positivity
  have ru : rms u ≤ β := by
    rw [rms, Real.sqrt_le_left hb, meanSq, ← Finset.mul_sum, inv_mul_le_iff₀ h]
    exact hu
  have rv : rms v ≤ ρ := by
    rw [rms, Real.sqrt_le_left hr, meanSq, ← Finset.mul_sum, inv_mul_le_iff₀ h]
    exact hv
  have rz : rms z ≤ rms (u + v) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h₀ i) (hz i) 2) (by positivity))
  have ht := (Real.sqrt_le_iff.mp (rz.trans
    ((rms_add u v).trans ((add_le_add ru rv).trans hs)))).2
  rw [meanSq, ← Finset.mul_sum, inv_mul_le_iff₀ h] at ht
  exact ht

end
end SectionConjecture.LogBound.TargetAccuracy
