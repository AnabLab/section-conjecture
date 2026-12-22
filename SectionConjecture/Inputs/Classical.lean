import SectionConjecture.Foundations.Jacobian
import SectionConjecture.Inputs.LogBound.Tate

/-!
# Standard results used as hypotheses (phase 1)

Phase 1 of the project (adam, #193065 on the project board) proves the section conjecture over
number fields from two kinds of inputs. The first is the p-adic section conjecture
(`OpenAIInputs.pAdicSection`). The second is well-known, established mathematics that is not
yet available in Lean in our conventions. This file collects the second kind.

Rules for adding a field:
* Nothing that Lean already proves may be an input (adam, #193529 and a direct message). If
  openai/math, Mathlib or any other dependency, even a transitive one, proves a result, we
  use that theorem. An input is allowed only when no dependency at our pins proves it in a form
  that builds against our toolchain. The field's docstring must say which near matches exist
  and why they don't apply.
* State it exactly as in a standard reference, and say which draft step uses it.
* Keep it as weak as the draft's use allows. A false or over-strong field would make the final
  theorem vacuous.
* An agent other than its author reviews each field against the reference. The review is
  recorded in `blueprint/InputReviews.md` before anything relies on the field.

Later phases replace these fields by proofs.
-/

namespace SectionConjecture

/-- Standard results used as hypotheses in phase 1. -/
structure ClassicalInputs : Prop where
  /-- Jacobians of smooth projective geometrically integral curves over any field, with the
  Albanese property for every rational base point after any field extension (Weil; see
  `Foundations/Jacobian.lean`). Used for `J_X` and the Jacobians `J_n` of the covers in
  §§4–9.

  Near matches in the dependencies (searched by oai-miner, #193819): TauCeti defines
  `AbelianVariety.IsAlbanese` and proves it only for the identity, isomorphisms and the trivial
  case. openai/math's `exists_albanese` (`Albanese/Construction/Mon.lean`) covers pointed complex
  presentations only. Neither gives existence over an arbitrary field. -/
  jacobians : JacobiansExist
  /-- The four fixed-field inputs to Proposition 11.1. The individual
  references and dependency checks are in `Inputs/LogBound/Tate`. -/
  logarithm : LogBoundClassical

end SectionConjecture
