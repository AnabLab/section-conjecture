import TauCeti.AlgebraicGeometry.AbelianVariety.Albanese
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange

/-!
# Smooth projective curves and their Jacobians (interface)

Part I needs the Jacobian `J_X` of a curve over a number field, and the Jacobians `J_n` of the
covers `C_n`, as abelian varieties over `K`. No construction is available in our conventions;
see `blueprint/PartI.md`, "Jacobian design". We therefore fix an interface:
* a smooth projective geometrically integral curve is a scheme over `Spec K` with these
  properties and Krull dimension one;
* its Jacobian is an abelian variety `J` over `K` together with, for every field extension `L/K`
  and every `L`-rational point `x₀` of `X_L`, an Abel–Jacobi morphism `X_L → J_L` with TauCeti's
  Albanese property (`IsAlbanese`).

This characterizes `J` without assuming a `K`-rational point, which matters here: the point is
what the section conjecture is about. Existence (`exists_jacobianData`) is classical (Weil;
Pic⁰ of a curve). It is the classical input `JacobiansExist`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry

variable (K : Type) [Field K]

/-- Base change of schemes over `Spec K` to `Spec L`, the same functor TauCeti uses for abelian
varieties (`AbelianVariety.baseChange_toOver`). -/
abbrev baseChangeOver (L : Type) [Field L] [Algebra K L] :
    Over (Spec (.of K)) ⥤ Over (Spec (.of L)) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- A smooth projective geometrically integral curve over `K`. -/
structure SmoothProjCurve where
  toOver : Over (Spec (.of K))
  [smooth : Smooth toOver.hom]
  [proper : IsProper toOver.hom]
  [geometricallyIntegral : GeometricallyIntegral toOver.hom]
  dim_eq_one : topologicalKrullDim toOver.left = 1

attribute [instance] SmoothProjCurve.smooth SmoothProjCurve.proper
  SmoothProjCurve.geometricallyIntegral

namespace SmoothProjCurve

variable {K}

/-- The base change `X_L`. -/
abbrev baseChange (X : SmoothProjCurve K) (L : Type) [Field L] [Algebra K L] :
    Over (Spec (.of L)) :=
  (baseChangeOver K L).obj X.toOver

/-- `L`-rational points of `X`. -/
abbrev Point (X : SmoothProjCurve K) (L : Type) [Field L] [Algebra K L] :=
  𝟙_ (Over (Spec (.of L))) ⟶ X.baseChange L

end SmoothProjCurve

/-- **Jacobian of a curve.** An abelian variety `J/K` with, over every extension `L/K` and for
every `L`-point `x₀`, an Abel–Jacobi morphism `X_L → J_L` that is Albanese for `(X_L, x₀)`. -/
structure JacobianData (X : SmoothProjCurve K) where
  J : AbelianVariety K
  abelJacobi : ∀ (L : Type) [Field L] [Algebra K L], X.Point L →
    (X.baseChange L ⟶ (J.baseChange L).toOver)
  isAlbanese : ∀ (L : Type) [Field L] [Algebra K L] (x₀ : X.Point L),
    AbelianVariety.IsAlbanese x₀ (abelJacobi L x₀)

/-- **Existence of Jacobians** (classical: Weil; Pic⁰ of a curve). Every smooth projective
geometrically integral curve over a field has a Jacobian in the sense of `JacobianData`. This is
a field of `ClassicalInputs` (`Inputs/Classical.lean`), per the phase-1 scope. -/
def JacobiansExist : Prop :=
  ∀ (K : Type) [Field K] (X : SmoothProjCurve K), Nonempty (JacobianData K X)

end SectionConjecture

end
