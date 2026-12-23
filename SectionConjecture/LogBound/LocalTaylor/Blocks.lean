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
  sorry

end
end SectionConjecture.LogBound.LocalTaylor
