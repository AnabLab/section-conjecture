import OAI.NumberTheory.ShaAV.Statement.AbVar
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-!
# Abelian varieties are projective
-/

open CategoryTheory AlgebraicGeometry SAV

namespace SectionConjecture.Standard

/-- **Standard result.** An abelian variety over a field is projective: it admits a
closed immersion into a projective space `ℙ^σ` over the base field, with `σ` finite
(openai/math's `IsProjective`).

Mumford, *Abelian Varieties*, §6, Application 1; Milne,
*Abelian Varieties* (2008 notes), Theorem 7.1.

Searched for a Lean proof (issue #99): Mathlib has no projective embeddings of abelian
varieties; openai/math has the notion (`IsProjective`, `LineBundle.IsVeryAmple`,
`Transcendence/Geo/Proj`) and the embedding of its complex CM abelian varieties
(`EmbeddedGroupCoefficients.Abelian.abelianProjectiveEmbedding`), but not this theorem
for `SAV.AbVar` (nor for proper group schemes over a field). -/
theorem AbVar.isProjective {k : Type} [Field k] (A : AbVar k) : IsProjective A.sch.hom := by
  sorry

end SectionConjecture.Standard
