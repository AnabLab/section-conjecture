import SectionConjecture.LogBound.LocalTaylor.Blocks
import SectionConjecture.LogBound.LocalTaylor.Change
import SectionConjecture.LogBound.LocalTaylor.Convolution
import SectionConjecture.LogBound.LocalTaylor.Truncation

/-!
# The collected Taylor gate and its inverse

The mode calculation in Lemma 21.5 (`lem:fixD`), between
the scalar estimates of addendum Lemma 24 (`lem:integral`)
and the permutation criterion of Lemma 21.4 (`lem:permfix`).
The input includes the expansions of the frame coefficients in
the integral group algebra, through the specified precision.
No assumption on the decomposition of the gate is made.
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

variable [Fintype X] [UltrametricAbsoluteValue ℂ]

/-- The two local series and the unit endpoint in the normalized
coordinate of [S], equation `eq:energy-gate`. -/
structure Frame (ρ : Γ →* Equiv.Perm X) (n : ℕ) where
  endpoint : ℂ
  unit : ν endpoint = 1
  forward : ℕ → Matrix X X ℂ
  backward : ℕ → Matrix X X ℂ
  product : InverseTo n forward backward
  direct : ∀ i < n, Coefficient ρ (forward i)
  reverse : ∀ i < n, Coefficient ρ (backward i)

namespace Frame

variable (A B : Frame ρ n)

/-- The frame at the outgoing endpoint, the scalar reexpansion,
and the inverse frame at the incoming endpoint, applied right to left. -/
def transport : Matrix (X × Fin n) (X × Fin n) ℂ :=
  jet n B.forward * ((1 : Matrix X X ℂ) ⊗ₖ reexpand n A.endpoint B.endpoint) *
    jet n A.backward

/-- The coefficient bound for the whole gate, with one mode matrix per g. -/
theorem collected : Collected ρ (A.transport B) :=
  ((collected_jet B.direct).mul
    (Collected.modes ρ (reexpand_bound n A.unit B.unit))).mul (collected_jet A.reverse)

/-- Reversing the endpoints and using the very same frames gives
the inverse, as in [S], lines 9256–9261. -/
theorem reverse_transport : A.transport B * B.transport A = 1 := by
  have ha : A.endpoint ≠ 0 := by
    intro h
    simpa [h] using A.unit
  have hb : B.endpoint ≠ 0 := by
    intro h
    simpa [h] using B.unit
  have hi : jet n A.backward * jet n A.forward = 1 :=
    mul_eq_one_comm.mp (jet_inverse A.product)
  unfold transport
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (jet n A.backward), hi,
    Matrix.mul_one, Matrix.mul_assoc (jet n B.forward), ← mul_kronecker_mul,
    reexpand_inverse n ha hb, Matrix.one_mul, one_kronecker_one, Matrix.mul_one,
    jet_inverse B.product]

/-- The two expansions of Lemma 21.5 for a single matrix unit.
The order of the indexing group does not grow with the mode count. -/
theorem expansions :
    ∃ U : (Matrix (X × Fin n) (X × Fin n) ℂ)ˣ,
      U.val = A.transport B ∧ U.inv = B.transport A ∧
      Collected ρ U.val ∧ Collected ρ U.inv :=
  ⟨⟨A.transport B, B.transport A, A.reverse_transport B, B.reverse_transport A⟩,
    rfl, rfl, A.collected B, B.collected A⟩

end Frame

end
end SectionConjecture.LogBound.LocalTaylor
