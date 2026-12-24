import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Phase2.Jacobians
import SectionConjecture.Standard.CurveModel

/-!
# The model and the Jacobian of a curve function field

Items A2 and A3 of the Theorem 5.1 work list (#557). Theorem 5.1 (`thm:metrotower`,
splitglobal.tex l.66) and the sections before it use the Jacobian `J_X` of the curve and the
Jacobians `J_n = J_{C_n}` of its covers, which need not have rational points.

Both objects exist by proved theorems, and here we choose them:
* `IsCurveFunctionField.model`: a smooth projective geometrically integral curve with function
  field `F`, from `IsCurveFunctionField.exists_smoothProjCurve` (`Standard/CurveModel.lean`),
  with its generic point `IsCurveFunctionField.toModel`;
* `SmoothProjCurve.jacobianData`: the Jacobian of a curve over any field, with its Abel–Jacobi
  maps over every extension with a point, from `Phase2.jacobiansExist`;
* `SmoothProjCurve.jacobian` and `IsCurveFunctionField.jacobian`: the Jacobian as an
  openai/math abelian variety `SAV.AbVar K`, the convention of `defect` and `OmissionLevel`.

The choices are unique up to isomorphism, but nothing here depends on that.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory

namespace SmoothProjCurve

variable {K : Type} [Field K] (X : SmoothProjCurve K)

/-- The Jacobian of a smooth projective geometrically integral curve over a field, with its
Abel–Jacobi maps over every extension with a point, chosen by `Phase2.jacobiansExist`. -/
def jacobianData : JacobianData K X :=
  (Phase2.jacobiansExist K X).some

/-- The Jacobian `J_X` as an openai/math abelian variety. -/
def jacobian : SAV.AbVar K :=
  ofTC X.jacobianData.J

@[simp] theorem jacobian_toTC : X.jacobian.toTC = X.jacobianData.J := rfl

/-- The Abel–Jacobi map `X_L → (J_X)_L` based at an `L`-point `x₀`. -/
def abelJacobi (L : Type) [Field L] [Algebra K L] (x₀ : X.Point L) :
    X.baseChange L ⟶ (X.jacobian.toTC.baseChange L).toOver :=
  X.jacobianData.abelJacobi L x₀

/-- The Abel–Jacobi map based at `x₀` is Albanese for `(X_L, x₀)`. -/
theorem isAlbanese_abelJacobi (L : Type) [Field L] [Algebra K L] (x₀ : X.Point L) :
    TauCeti.AlgebraicGeometry.AbelianVariety.IsAlbanese x₀ (X.abelJacobi L x₀) :=
  X.jacobianData.isAlbanese L x₀

end SmoothProjCurve

namespace IsCurveFunctionField

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
  (hF : IsCurveFunctionField K F)

/-- A smooth projective geometrically integral model of a curve function field, chosen by
`IsCurveFunctionField.exists_smoothProjCurve`. -/
def model : SmoothProjCurve K :=
  hF.exists_smoothProjCurve.choose

/-- The generic point `Spec F → X` of the model. -/
def toModel : SAV.spec K F ⟶ hF.model.toOver :=
  hF.exists_smoothProjCurve.choose_spec.choose

theorem flat_toModel : Flat hF.toModel.left :=
  hF.exists_smoothProjCurve.choose_spec.choose_spec.1

theorem mono_toModel : Mono hF.toModel.left :=
  hF.exists_smoothProjCurve.choose_spec.choose_spec.2

/-- The Jacobian of a curve function field: the Jacobian of its model. -/
def jacobian : SAV.AbVar K :=
  hF.model.jacobian

end IsCurveFunctionField

end SectionConjecture
