import SectionConjecture.Curves.Pi1
import SectionConjecture.Inputs.SplitSheets
import SectionConjecture.Inputs.AbelianZP
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Results of openai/math used as hypotheses

openai/math results are taken as correct. When a result the draft uses has no Lean statement
in openai/math at the pinned commit, it appears here as a field of `OpenAIInputs`, stated as
in the preprint, with a reference. Results that openai/math proves in Lean are used directly
and are never fields here (adam, #193529). The same holds for Mathlib and every other
dependency.
For example, Sha finiteness is `SAV.AbVar.finite_tateShafarevich` in
`OAI/NumberTheory/ShaAV/Comparator.lean`.

The remaining results of S, M and A used in Parts II–III are being stated as
their foundations land (see `SectionConjecture/LogBound/`).
-/

namespace SectionConjecture

/-- **The p-adic section conjecture.** openai/math, *The p-adic section conjecture*
(6 October 2026), Theorem `thm:section` (`build/sections/01-introduction.tex`, l. 31): for
every prime `p`, every finite extension `k/ℚ_p` and every smooth proper geometrically connected
curve `X/k` of genus at least two, the point map `X(k) → {sections}/π₁(X_k̄)` is bijective.
It is used as the local section theorem in draft Cor 9.4 (`cor:full`). -/
def PAdicSectionConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (F : Type) [Field F] [Algebra k F],
    IsCurveFunctionField k F → 2 ≤ genus k F → SectionConjectureFor k F

/-- The openai/math results the proof uses that are not formalized there. -/
structure OpenAIInputs : Prop where
  pAdicSection : PAdicSectionConjecture
  /-- S, proof of Proposition `approx:packets` (iii), lines 3281–3584,
  after Lemma `approx:ball`. Used in §§11–12. -/
  splitSheets : Inputs.SplitSheets.FromBall
  /-- Abelian Zilber–Pink, `thm:nondensity`,
  `build/sections/01-introduction.tex` lines 67–71. Used in Lemma 7.3 (`lem:zpopen`). -/
  relativeAbelianZP : Inputs.RelativeAbelianZP

/-- Specialization with ambient variety G itself. -/
theorem OpenAIInputs.abelianZP (oai : OpenAIInputs) : Inputs.AbelianZP :=
  oai.relativeAbelianZP.whole

end SectionConjecture
