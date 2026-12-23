import SectionConjecture.LogBound.LocalTaylor.Data

/-!
# Collecting the truncated Taylor blocks

Lemma 21.5 (`lem:fixD`). The order of the series is independent
of the finite group used to index the expansion.
-/

open Matrix

namespace SectionConjecture.LogBound.LocalTaylor

noncomputable section

open OAI.NumberTheory.Transcendence
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Kronecker

variable {X Γ : Type} [DecidableEq X] [Group Γ] [Fintype Γ]
  {ρ : Γ →* Equiv.Perm X} {n : ℕ}

variable [UltrametricAbsoluteValue ℂ]

/-- Lemma 21.5 (`lem:fixD`), truncated multiplication on the modes.
Choose the coefficients of F through degree n−1. For each g put
them on the lower diagonals of a single mode matrix and zero above.
Use the Kronecker entry formula to recover the given Taylor action. -/
theorem collected_jet {F : ℕ → Matrix X X ℂ}
    (h : ∀ i < n, Coefficient ρ (F i)) : Collected ρ (jet n F) := by
  classical
  unfold Coefficient at h
  choose c hc hν using h
  let B (g : Γ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    if j.val ≤ i.val then c (i.val - j.val) (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt) g
    else 0
  refine ⟨B, ?_, fun g ↦ ⟨zero_le_one, fun i j ↦ ?_⟩⟩
  · ext ⟨x, i⟩ ⟨y, j⟩
    by_cases hji : j.val ≤ i.val
    · have hlt : i.val - j.val < n := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
      simp only [jet, Matrix.of_apply, hji, ite_true, hc _ hlt, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, B, mul_comm]
    · simp only [jet, Matrix.of_apply, hji, ite_false, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, B, mul_zero, Finset.sum_const_zero]
  · dsimp only [B, Matrix.of_apply]
    split
    · exact hν _ _ _
    · simp

end
end SectionConjecture.LogBound.LocalTaylor
