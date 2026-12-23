import SectionConjecture.Foundations.Jacobian
import SectionConjecture.Standard.AlbaneseBridge
import SectionConjecture.Standard.AlbaneseModel

/-!
# Phase 2: existence of Jacobians

Proves the input `ClassicalInputs.jacobians`. See `blueprint/Phase2.md`.
-/

namespace SectionConjecture.Phase2

/-- Phase 2. Existence of Jacobians (Weil): every
smooth projective geometrically integral curve `X` over a field `K` has a Jacobian in the
sense of `JacobianData`. That is an abelian variety `J/K` with, over every extension `L/K`
and for every `L`-point `x₀`, an Abel–Jacobi morphism `X_L → J_L` that is Albanese for
`(X_L, x₀)`. J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell and
J. H. Silverman, eds., Springer 1986).

The neutral Picard scheme descends from a finite extension on which the curve
has a point. Dualize its abelian part and apply the pointed universal property
over each extension (cf. Milne, Proposition 6.1). -/
theorem jacobiansExist : JacobiansExist := by
  exact JacobianExistence.jacobiansExist_of_albaneseModel (@JacobianExistence.exists_albaneseModel)

end SectionConjecture.Phase2
