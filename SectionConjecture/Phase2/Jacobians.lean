import SectionConjecture.Foundations.Jacobian

/-!
# Phase 2: existence of Jacobians

Proves the input `ClassicalInputs.jacobians`. See `blueprint/Phase2.md`.
-/

namespace SectionConjecture.Phase2

/-- **Large, needs further decomposition.** Phase 2. Existence of Jacobians (Weil): every
smooth projective geometrically integral curve `X` over a field `K` has a Jacobian in the
sense of `JacobianData`. That is an abelian variety `J/K` with, over every extension `L/K`
and for every `L`-point `x₀`, an Abel–Jacobi morphism `X_L → J_L` that is Albanese for
`(X_L, x₀)`. J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell and
J. H. Silverman, eds., Springer 1986).

Near matches in the dependencies are listed at `ClassicalInputs.jacobians`
(`Inputs/Classical.lean`): TauCeti's `AbelianVariety.IsAlbanese`, and openai/math's
`exists_albanese` for pointed complex presentations. -/
theorem jacobiansExist : JacobiansExist := by
  sorry

end SectionConjecture.Phase2
