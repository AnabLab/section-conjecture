import SectionConjecture.LogBound.TorusSamples.LocalTape
import SectionConjecture.LogBound.TorusSamples.LocalParameters

/-!
# Fixing the arithmetic data of the scalar arc

Trperiod 766–855 and 922–935. Choose the comparison field, time,
digit rule, switches and basis interpolants after the local field
is specified but before imposing the neighbourhood of the multiple.
-/

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds
open MovingGates.Radial Coding OutputJets Components

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
  {K : IntermediateField ℚ k} {J : Finset (PadicAlgCl p)} {R : ℕ}

theorem FixedField.number (D : FixedField K J) : NumberField D.F := by
  have := D.finite
  exact NumberField.of_module_finite ℚ _

attribute [local instance] FixedField.number

/-- The field, the arc rule and both switches on that same field. -/
structure ArcInput (V : FI) (K : IntermediateField ℚ k) (J : Finset (PadicAlgCl p)) (R : ℕ) where
  ground : FixedField K J
  rule : Ground.Rule ground.φ (localPlace ground.ξ) ⟨p, Fact.out⟩ (2 * R - 1)
  pair : Pair V ⟨p, Fact.out⟩ rule.t R
  polys : Polynomials V pair.β R

theorem ArcInput.exists_for [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] (V : FI)
    (K : IntermediateField ℚ k) [FiniteDimensional ℚ K] (J : Finset (PadicAlgCl p)) (hR : 0 < R) :
    Nonempty (ArcInput V K J R) := by
  obtain ⟨D⟩ := fixed_field K J
  obtain ⟨U⟩ := D.rule (show 0 < 2 * R - 1 by omega)
  obtain ⟨q⟩ := Pair.exists_pair V ⟨p, Fact.out⟩ U.t hR
  obtain ⟨b⟩ := Polynomials.exists_for V q.primitive hR
  exact ⟨D, U, q, b⟩

end
end SectionConjecture.LogBound.TorusSamples
