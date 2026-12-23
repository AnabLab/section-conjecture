import SectionConjecture.PartI.Main
import SectionConjecture.LogBound.Main
import SectionConjecture.Phase2.ClassicalInputs

/-!
# The section conjecture over number fields

Draft Thm 1.1 (`thm:main6`): for a number field `K` and a smooth proper geometrically
connected curve `X/K` of genus at least two, the point map `X(K) → 𝒮(X/K)` is bijective,
assuming only the two openai/math results in `OpenAIInputs`. The classical results in
`ClassicalInputs` are proved (`Phase2.classicalInputs`).

It combines Part I (`section_conjecture_of_logBound`, draft §§2–9) with Parts II–III
(`logBound`, draft §§10–24 and Apps. A–C). The remaining `sorry`s live in those two halves.
-/

namespace SectionConjecture

/-- **The section conjecture over number fields** (draft Thm 1.1, `thm:main6`). -/
theorem section_conjecture (oai : OpenAIInputs) (K : Type) [Field K] [NumberField K]
    (F : Type) [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) : SectionConjectureFor K F :=
  section_conjecture_of_logBound oai Phase2.classicalInputs
    (logBound oai Phase2.classicalInputs) K F hF hg

end SectionConjecture
