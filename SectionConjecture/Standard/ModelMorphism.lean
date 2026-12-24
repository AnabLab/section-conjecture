import OAI.AlgebraicGeometry.NumericalDimension.CurveProjection
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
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

The extension is openai/math's
`OAI.NumericalDimensionOne.exists_extension_from_functionField_of_smooth_curve`, which spreads out
the valuative lifts at the stalks (valuation rings, since the curve is smooth of relative dimension
one). Uniqueness is Mathlib's `ext_of_isDominant_of_isSeparated`. Flatness of `ηY` isn't needed. -/
theorem exists_unique_model_hom {k E F : Type} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] (X Y : SmoothProjCurve k) (ηX : SAV.spec k E ⟶ X.toOver)
    (hηX : Flat ηX.left ∧ Mono ηX.left) (ηY : SAV.spec k F ⟶ Y.toOver)
    (hηY : Flat ηY.left ∧ Mono ηY.left) (ι : F →ₐ[k] E) :
    ∃! m : X.toOver ⟶ Y.toOver, ηX ≫ m = SAV.specMap ι ≫ ηY := by
  -- Flatness of `ηY` isn't needed.
  have _ := hηY
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsLocallyNoetherian X.toOver.left :=
    LocallyOfFiniteType.isLocallyNoetherian X.toOver.hom
  have : SmoothOfRelativeDimension 1 X.toOver.hom :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun x ↦ by
      exact_mod_cast (X.toOver.hom.rdim_eq_dim x).trans X.dim_eq_one⟩
  -- `ηX` is the generic point of `X`, up to an isomorphism `Spec E ≅ Spec K(X)`.
  obtain ⟨i, hi⟩ := (Scheme.Hom.flat_mono_iff_generic ηX.left).mp hηX
  let g : Spec X.toOver.left.functionField ⟶ Y.toOver.left :=
    i.inv ≫ (SAV.specMap ι).left ≫ ηY.left
  have hg : g ≫ Y.toOver.hom =
      X.toOver.left.fromSpecStalk (genericPoint _) ≫ X.toOver.hom := by
    rw [← cancel_epi i.hom]
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc, Over.w]
    rw [reassoc_of% hi, Over.w]
  obtain ⟨f, hf, hfo⟩ :=
    OAI.NumericalDimensionOne.exists_extension_from_functionField_of_smooth_curve
      X.toOver.hom Y.toOver.hom g hg
  have key : ηX.left ≫ f = (SAV.specMap ι).left ≫ ηY.left := by
    rw [← hi, Category.assoc, hf]
    simp [g]
  refine ⟨Over.homMk f hfo, Over.OverMorphism.ext key, fun m hm ↦ ?_⟩
  have : Nonempty (SAV.spec k E).left := inferInstanceAs (Nonempty (Spec (.of E)))
  have : Flat ηX.left := hηX.1
  have : IsDominant ηX.left := ηX.left.isDominant_of_flat
  ext1
  refine ext_of_isDominant_of_isSeparated Y.toOver.hom (by simp [hfo]) ηX.left ?_
  simpa [key] using congr($(hm).left)

end SectionConjecture.Standard
