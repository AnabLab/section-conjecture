import SectionConjecture.Foundations.AbelJacobiSystem

/-!
# Existence of a coherent system of Abel–Jacobi maps

The Jacobian of a curve with its canonical maps `f^P : z ↦ [z - P]` is an `AbelJacobiSystem`.
-/

namespace SectionConjecture.SmoothProjCurve

variable {K : Type} [Field K]

/-- **Standard result.** (The Jacobian variety and its canonical maps.) A smooth projective
geometrically integral curve `X` over a field `K` has an `AbelJacobiSystem`: an abelian variety
`J/K` with, for every field `L/K` and `y₀ ∈ X(L)`, an Albanese map `X_L → J_L` based at `y₀`, such
that changing the base point translates and the maps commute with base change of fields.

Reference: J. S. Milne, *Jacobian varieties*, Ch. VII of *Arithmetic Geometry* (Storrs, 1984),
Springer, 1986, pp. 167–212.
* Thm. 1.1: there is an abelian variety `J/K` and a morphism of functors `P⁰_X → J`, bijective on
  `T`-points whenever `X(T) ≠ ∅`. So `J_L` is the Jacobian of `X_L` for every field `L/K`.
* §2: for a point `P`, the map `f^P : X → J` sends `Q` to the class `[Q - P]`, and "if `P'` is a
  second point on `C`, then `f^{P'}` is the composite of `f^P` with the translation map
  `t_{[P-P']}`" (`abelJacobi_translate`). `f^P` is the morphism classifying a family of degree-0
  line bundles, so it commutes with base change of fields (`abelJacobi_baseChange`).
* Prop. 6.1: `f^P` has the Albanese universal property (`isAlbanese`).

Lean: Mathlib has no Jacobians or Picard schemes of curves. TauCeti has the Albanese property
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsAlbanese`) but no construction of a Jacobian. In
this repository `Phase2.jacobiansExist` (via `Standard/AlbaneseModel.lean`,
`Standard/PicardDescent.lean` and `Standard/PointedAlbanese.lean`) proves `JacobianData`. It
builds the Albanese map at each base point separately, from a line bundle that depends on the
point, so it does not prove either coherence condition. -/
theorem exists_abelJacobiSystem (X : SmoothProjCurve K) : Nonempty X.AbelJacobiSystem := by
  sorry

end SectionConjecture.SmoothProjCurve
