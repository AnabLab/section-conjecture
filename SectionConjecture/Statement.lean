import SectionConjecture.PartI.Main
import SectionConjecture.LogBound.Main

/-!
# The section conjecture over number fields

Draft Thm 1.1 (`thm:main6`): for a number field `K` and a smooth proper geometrically
connected curve `X/K` of genus at least two, the point map `X(K) → 𝒮(X/K)` is bijective,
assuming the openai/math results in `OpenAIInputs` and the standard results in
`ClassicalInputs` (phase 1).

It combines Part I (`section_conjecture_of_logBound`, draft §§2–9) with Parts II–III
(`logBound`, draft §§10–24 and Apps. A–C). The remaining `sorry`s live in those two halves.
-/

namespace SectionConjecture

/-- **The section conjecture over number fields** (draft Thm 1.1, `thm:main6`). -/
theorem section_conjecture (oai : OpenAIInputs) (ci : ClassicalInputs) (K : Type) [Field K] [NumberField K]
    (F : Type) [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) : SectionConjectureFor K F :=
  section_conjecture_of_logBound oai ci (logBound oai ci) K F hF hg

end SectionConjecture
