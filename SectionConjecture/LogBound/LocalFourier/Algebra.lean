import SectionConjecture.LogBound.LocalTaylor.Data

/-!
# Integral linear combinations of joint permutations

At a fixed index in Lemma 21.5 (`lem:fixD`), sums and products of
coefficients stay in the same integral group algebra. These calculations
are on the repeated labels before attaching the mode register.
-/

namespace SectionConjecture.LogBound.LocalFourier

noncomputable section

open OAI.NumberTheory.Transcendence
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open LocalTaylor

variable {L Γ : Type} [DecidableEq L] [Group Γ] [Fintype Γ]
  [UltrametricAbsoluteValue ℂ] {ρ : Γ →* Equiv.Perm L}

/-- A single permutation with integral weight. -/
theorem single (ρ : Γ →* Equiv.Perm L) (g : Γ) {z : ℂ} (hz : ν z ≤ 1) :
    Coefficient ρ (z • (ρ g).pmat ℂ) := by
  classical
  refine ⟨fun h => if h = g then z else 0, ?_, fun h => ?_⟩
  · rw [Fintype.sum_eq_single g]
    · simp
    · intro h hh
      simp [hh]
  · dsimp only
    split
    · exact hz
    · simp

/-- The coefficients can be collected over the original group even
if different permutations coincide on the given string length. -/
theorem sum {I : Type} (s : Finset I) {f : I → Matrix L L ℂ}
    (h : ∀ i ∈ s, Coefficient ρ (f i)) : Coefficient ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using single ρ 1 (z := 0) (by simp)
  | @insert i s hi ih =>
    obtain ⟨c,hc,bc⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨d,hd,bd⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨fun g => c g + d g, ?_, fun g => ?_⟩
    · rw [Finset.sum_insert hi, hc, hd]
      simp only [add_smul, Finset.sum_add_distrib]
    · exact (ultrametric _ _).trans (max_le (bc g) (bd g))

/-- Integral scalar multiplication. -/
theorem smul {z : ℂ} (hz : ν z ≤ 1) {A : Matrix L L ℂ} (h : Coefficient ρ A) :
    Coefficient ρ (z • A) := by
  obtain ⟨c,rfl,hc⟩ := h
  refine ⟨fun g => z * c g, ?_, fun g => ?_⟩
  · simp only [Finset.smul_sum, smul_smul]
  · rw [map_mul]
    exact (mul_le_of_le_one_left (ν.nonneg _) hz).trans (hc g)

/-- Products may be expanded in order. No commutativity or faithfulness
is needed for the action. -/
theorem mul [Fintype L] {A B : Matrix L L ℂ} (h : Coefficient ρ A) (k : Coefficient ρ B) :
    Coefficient ρ (A * B) := by
  obtain ⟨c,rfl,hc⟩ := h
  obtain ⟨d,rfl,hd⟩ := k
  rw [Matrix.sum_mul]
  apply sum
  intro g _
  rw [Matrix.mul_sum]
  apply sum
  intro u _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Equiv.pmat_mul_perm, ← map_mul]
  apply single
  rw [map_mul]
  exact (mul_le_of_le_one_left (ν.nonneg _) (hc g)).trans (hd u)

end
end SectionConjecture.LogBound.LocalFourier
