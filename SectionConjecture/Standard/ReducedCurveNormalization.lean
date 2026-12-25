import SectionConjecture.Standard.ReducedCurvePicZero
import TauCeti.FieldTheory.FunctionField.Basic

/-!
# The normalizations of the components of a reduced curve (N6.3 of the split of S1)

For a reduced proper curve `Y` over an algebraically closed field, the smooth projective curves with
the function fields of the components of `Y` map to `Y`, and are the normalizations of its
components (`ReducedCurve.IsNormalization`). This is the step of N6
(`NormalModel.exists_normalization`, #2237) that takes place over the residue field.
-/

noncomputable section

namespace SectionConjecture.ReducedCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence IsLocalRing

/-- **Standard result.** (N6.3 of the split of S1, #1977.) Let `Y` be a reduced proper scheme over
an algebraically closed field `κ`, all of whose irreducible components have dimension `1`. Let
`y_v : Spec L_v → Y` be the generic points of the components, each once, where `L_v` is the function
field of the component, and let `C_v` be a smooth projective curve over `κ` with function field
`L_v`. Then `y_v` extends to a morphism `ν_v : C_v → Y`, and the `ν_v` are the normalizations of
the components of `Y`: they are finite, they cover `Y`, and over a dense open `U ⊆ Y` they are open
immersions with disjoint images.

In the statement, `y_v` is a monomorphism, so `L_v` is the residue field of its image `|y_v|`. The
points `|y_v|` are distinct, no other point specializes to `|y_v|`, and every point of `Y` is a
specialization of some `|y_v|`. That the component has dimension `1` is the condition that `L_v` is
a function field of one variable over `κ`.

Proof in the literature: R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, II,
Exercise 3.8 (normalization) and I, §6; Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford,
2002, §4.1.2 and §7.5.
* `ν_v` exists since `C_v` is a smooth curve and `Y` is proper. It is not constant, hence finite,
  and its image is the closure of `|y_v|`. So the `ν_v` cover `Y`.
* Let `U` be the smooth locus of `Y`, which is dense as `Y` is reduced and `κ` is perfect, without
  the finitely many points on two components. Over `U`, `ν_v` is a finite birational morphism to an
  open subscheme of `Y` that is integral and normal, hence an isomorphism onto it: if `A ⊆ B` is
  finite, with the same fraction field, and `A` is integrally closed, then `A = B`.

Searched Mathlib, TauCeti, openai/math and this repository. None has the statement, but most steps
are there: the density of the smooth locus (Mathlib,
`Scheme.Hom.dense_smoothLocus_of_perfectField`), and in openai/math
(`AlgebraicGeometry/NumericalDimension/`) the extension from the generic point
(`exists_extension_from_functionField_of_smooth_curve`) and the finiteness of nonconstant maps
(`finite_of_proper_dominant_from_smooth_curve`). -/
theorem exists_isNormalization {κ : Type} [Field κ] [IsAlgClosed κ] {Y : SchFT κ} [IsProper Y.π]
    [IsReduced Y.X] {V : Type} [Fintype V] (L : V → Type) [∀ v, Field (L v)] [∀ v, Algebra κ (L v)]
    (hL : ∀ v, TauCeti.IsFunctionField κ (L v)) (y : ∀ v, Spec (.of (L v)) ⟶ Y.X)
    (hy : ∀ v, y v ≫ Y.π = Spec.map (CommRingCat.ofHom (algebraMap κ (L v))))
    (hmono : ∀ v, Mono (y v))
    (hinj : Function.Injective fun v => (y v).base (closedPoint (L v)))
    (hgen : ∀ v z, z ⤳ (y v).base (closedPoint (L v)) → z = (y v).base (closedPoint (L v)))
    (hcov : ∀ z, ∃ v, (y v).base (closedPoint (L v)) ⤳ z)
    (C : V → SmoothProjCurve κ) (ηC : ∀ v, SAV.spec κ (L v) ⟶ (C v).toOver)
    (hηC : ∀ v, Flat (ηC v).left ∧ Mono (ηC v).left) :
    ∃ ν : ∀ v, (C v).toSFT ⟶ Y, IsNormalization ν ∧ ∀ v, (ηC v).left ≫ (ν v).hom = y v := by
  sorry

end SectionConjecture.ReducedCurve
