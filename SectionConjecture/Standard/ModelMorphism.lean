import SectionConjecture.Standard.CurveModel

/-!
# Morphisms of smooth projective curves from extensions of function fields

Item A4a of the Theorem 5.1 work list (#557). The covers `C_n` of §5 (`sec:metrotower`,
splitglobal.tex l.9–14) are given by their function fields (`coverField`), and their maps to `X`,
the deck transformations and the maps between levels must be morphisms of the smooth projective
models. A model of a curve function field `F` is a `SmoothProjCurve` with a flat monomorphism
`Spec F → X`, the inclusion of the generic point (`IsCurveFunctionField.exists_smoothProjCurve`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

/-- **Standard result.** A `k`-embedding `ι : F → E` of curve function fields extends uniquely to
a morphism of smooth projective models that is compatible with the generic points. A rational map
from a regular curve to a proper scheme extends to a morphism, and the extension is unique since
the target is separated and the generic point is dense. R. Hartshorne, *Algebraic Geometry*,
Springer, 1977, Chapter I, Proposition 6.8 and Corollary 6.12, and Chapter II, Exercise 4.2; the
Stacks Project, Section 0BXX.

Searched Mathlib, TauCeti and openai/math: openai/math has the existence of models
(`IsCurveFunctionField.exists_smoothProjCurve` here) and the valuative criterion, but not the
extension of rational maps from curves. -/
theorem exists_unique_model_hom {k E F : Type} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] (X Y : SmoothProjCurve k) (ηX : SAV.spec k E ⟶ X.toOver)
    (hηX : Flat ηX.left ∧ Mono ηX.left) (ηY : SAV.spec k F ⟶ Y.toOver)
    (hηY : Flat ηY.left ∧ Mono ηY.left) (ι : F →ₐ[k] E) :
    ∃! m : X.toOver ⟶ Y.toOver, ηX ≫ m = SAV.specMap ι ≫ ηY := by
  sorry

end SectionConjecture.Standard
