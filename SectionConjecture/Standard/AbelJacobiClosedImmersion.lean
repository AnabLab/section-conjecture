import SectionConjecture.Foundations.Jacobian
import SectionConjecture.Standard.AbelJacobiMono

/-!
# The Abel–Jacobi map of a curve of positive genus is a closed immersion

Used for the Abel map on good models (draft §2, `intnorms.tex` l.3–9), on the special fibre.

Searched Mathlib, TauCeti and OAI: OAI constructs Picard schemes of curves and their Abel maps
(`OAI.AlgebraicGeometry.FunctionFieldBSD`), and this project proves that a based Abel map
separates points (`SmoothProjCurve.exists_abel_injective`), but no closed immersion is proved.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

/-- **Standard result.** Let `X` be a smooth projective geometrically integral curve over a
field `K` whose Jacobian `J` has positive dimension (that is, `X` has positive genus). For every
field `L/K` and `x₀ ∈ X(L)`, the Abel–Jacobi map `X_L → J_L` based at `x₀` is a closed
immersion.
The map has the Albanese property for `(X_L, x₀)`, so it is the canonical map `x ↦ [x - x₀]`
into the Jacobian up to an isomorphism (J. S. Milne, *Jacobian varieties*, in *Arithmetic
Geometry*, Cornell–Silverman eds., Springer, 1986, Proposition 6.1), and the canonical map of a
curve of positive genus is a closed immersion (*loc. cit.*, Proposition 2.3). -/
theorem isClosedImmersion_abelJacobi {K : Type} [Field K] {X : SmoothProjCurve K}
    (𝒥 : JacobianData K X) (hg : 0 < 𝒥.J.dim) (L : Type) [Field L] [Algebra K L]
    (x₀ : X.Point L) : IsClosedImmersion (𝒥.abelJacobi L x₀).left := by
  have := isProper_abelJacobi 𝒥 L x₀
  have := universallyInjective_abelJacobi 𝒥 hg L x₀
  have := formallyUnramified_abelJacobi 𝒥 hg L x₀
  exact isClosedImmersion_of_universallyInjective_of_formallyUnramified _

end SectionConjecture.Standard
