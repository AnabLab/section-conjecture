import SectionConjecture.Inputs.OpenAI

/-!
# The section conjecture over number fields

Draft Thm 1.1 (`thm:main6`): for a number field `K` and a smooth proper geometrically
connected curve `X/K` of genus at least two, the point map `X(K) → 𝒮(X/K)` is bijective,
assuming the openai/math results in `OpenAIInputs`.
-/

namespace SectionConjecture

/-- **The section conjecture over number fields** (draft Thm 1.1, `thm:main6`). -/
theorem section_conjecture (oai : OpenAIInputs) (K : Type) [Field K] [NumberField K]
    (F : Type) [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) : SectionConjectureFor K F := by
  sorry

end SectionConjecture
