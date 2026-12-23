import SectionConjecture.Inputs.AbelianZP

/-!
# Phase 2: abelian Zilber–Pink non-density

Proves the input `OpenAIInputs.relativeAbelianZP`. See `blueprint/Phase2.md`.
-/

namespace SectionConjecture.Phase2

/-- **Large, needs further decomposition.** Phase 2. Abelian Zilber–Pink non-density for an
abelian subvariety `A` of `G`: openai/math, *The Abelian Zilber–Pink Conjecture*
(24 September 2026), Theorem `thm:nondensity` (`build/sections/01-introduction.tex`,
lines 59–71), with dimensions and exceptional sets computed inside `A`. The preprint is in
the openai/math package:
`.lake/packages/OAI/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/`.

This is the theorem for `A` itself. So one route is the case `A = G`
(`Inputs.AbelianZP`), together with `A` as an abelian variety. openai/math has no Lean
statement of the theorem at the pinned commit (`Inputs/OpenAI.lean`). -/
theorem relativeAbelianZP : Inputs.RelativeAbelianZP := by
  sorry

end SectionConjecture.Phase2
