import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.InequalityProofs

/-!
# One price family for all the comparisons

Section 23.8, item 1 and [S], lines 4276–4339. Use the
simultaneous local laws of the pinned field comparison directly.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts

/-- Fix the local kernels and their one common geometric
functional for all positive parameters, before any choices
of coefficients, exponents, replicas or samples. -/
theorem available : Nonempty (Roof qbar Set.univ) :=
  FieldComparison.AdelicPriceExistence.holds

end
end SectionConjecture.LogBound.RowLaws
