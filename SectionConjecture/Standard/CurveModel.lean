import OAI.NumberTheory.ShaAV.Statement.AbVar
import SectionConjecture.Curves.Places
import SectionConjecture.Foundations.Jacobian

/-!
# Smooth proper models of curve function fields

Draft Cor 9.4 (`cor:full`), last sentence, uses the Abel map on such a model.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory

/-- A function field of one variable over a field of characteristic zero, which is
algebraically closed in it, has a smooth proper geometrically integral curve as its
model. The flat monomorphism identifies the generic point with `Spec F`. On any
nonempty affine open this is localization to the fraction field.

This is not an input: it follows from openai/math and Mathlib. A route:
* `OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.projective_field_model` gives an
  integral projective model `X` with a flat monomorphism `Spec F ⟶ X` over `K`.
* Its generic point is in the smooth locus `U`, by Mathlib's
  `AlgebraicGeometry.Scheme.Hom.genericPoint_mem_smoothLocus_of_perfectField`.
* The field `compactify` of `OAI.NumberTheory.Transcendence.Resolution.assembled`
  embeds `U` as a dense open subscheme of a smooth projective `Y`.
* The global sections of `Y` are integral over `K` and embed in `F`, so they are `K`.
  Then `Y` is geometrically connected and geometrically integral, by
  `proper_field_geometricallyConnected_of_appTop_isIso` and
  `proper_smooth_geometricallyIntegral_of_geometricallyConnected` in openai/math.
* The dimension is the transcendence degree, which is one.

`OAI/NumberTheory/PiExponent/Geometry/CurveNormalization*.lean` is an alternative: it
builds the normalization of the projective line in a function field.

See also the Stacks Project, Theorem 53.2.6 and Lemmas 53.2.8 and 33.8.6. -/
theorem IsCurveFunctionField.exists_smoothProjCurve {K F : Type} [Field K] [CharZero K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) :
    ∃ (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver), Flat η.left ∧ Mono η.left := by
  sorry

end SectionConjecture
