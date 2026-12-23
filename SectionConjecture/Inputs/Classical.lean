import SectionConjecture.Foundations.Jacobian
import SectionConjecture.Inputs.LogBound.Tate

/-!
# Classical results that the two halves of the proof use

These are established theorems of the literature that no dependency proves in our
conventions. Phase 1 of the project first assumed them (adam, #193065 on the project board).
Now every field is proved, in `Phase2.classicalInputs`, and the main theorem
`section_conjecture` no longer assumes any of them. It assumes only `OpenAIInputs`.

The structure stays for now as a hypothesis of the lemmas in Part I and in the proof of the
logarithm bound, so that they needn't import the proofs. It can go once phase 1 is finished.

Don't add a field for a result that isn't proved. `Phase2.classicalInputs` would then need a
`sorry`, and the main theorem uses it. State an open result as a goal instead (AGENTS.md).
The reviews of the fields against the literature are in `blueprint/InputReviews.md`.
-/

namespace SectionConjecture

/-- Classical results that the two halves of the proof take as a hypothesis. All of them are
proved, in `Phase2.classicalInputs`. -/
structure ClassicalInputs : Prop where
  /-- Jacobians of smooth projective geometrically integral curves over any field, with the
  Albanese property for every rational base point after any field extension (Weil; see
  `Foundations/Jacobian.lean`). Used for `J_X` and the Jacobians `J_n` of the covers in
  §§4–9. Proved in `Phase2.jacobiansExist`. -/
  jacobians : JacobiansExist
  /-- The four fixed-field inputs to Proposition 11.1. The individual references are in
  `Inputs/LogBound/Tate`. Proved in `Standard.integralEndomorphisms`,
  `Standard.faltings_semisimplicity`, `Standard.faltings_commutant` and
  `Phase2.bogomolov`. -/
  logarithm : LogBoundClassical

end SectionConjecture
