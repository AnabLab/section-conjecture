import OAI.NumberTheory.ShaAV.Statement.AbVar
import SectionConjecture.Curves.Places
import SectionConjecture.Foundations.Jacobian

/-!
# Smooth proper models of curve function fields

Draft Cor 9.4 (`cor:full`), last sentence, uses the Abel map on such a model.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory

/-- **Standard result.** A function field of one variable over a perfect field
which is algebraically closed in it has a smooth proper geometrically integral
curve as its model. The flat monomorphism identifies the generic point with
`Spec F`. On any nonempty affine open this is localization to the fraction field.

See the Stacks Project, Theorem 53.2.6 and Lemma 53.2.8 for the nonsingular
projective model and smoothness, and Lemma 33.8.6 for geometric irreducibility.
Smoothness gives geometric reducedness.

Searched Mathlib, TauCeti, Belyi and openai/math. In openai/math,
`OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.projective_field_model`
gives an integral projective model without smoothness, and `field_model`
requires positive characteristic and a resolution hypothesis. -/
theorem IsCurveFunctionField.exists_smoothProjCurve {K F : Type} [Field K] [PerfectField K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) :
    ∃ (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver), Flat η.left ∧ Mono η.left := by
  sorry

end SectionConjecture
