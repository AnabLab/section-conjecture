import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
import OAI.NumberTheory.ShaAV.Statement.AbVar
import SectionConjecture.Curves.Places
import SectionConjecture.Foundations.Jacobian
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField

/-! # The function field of a smooth projective curve -/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

/-- A smooth projective geometrically integral curve has a finitely generated function field of
transcendence degree one with exactly the ground field as its constants. The canonical morphism
from the spectrum of that field to the curve is a flat monomorphism. -/
theorem SmoothProjCurve.exists_curveFunctionField {k : Type} [Field k]
    (X : SmoothProjCurve k) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (η : SAV.spec k E ⟶ X.toOver),
      IsCurveFunctionField k E ∧ Flat η.left ∧ Mono η.left := by
  let : X.toOver.left.Over (Spec (.of k)) := ⟨X.toOver.hom⟩
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : LocallyOfFiniteType (X.toOver.left ↘ Spec (.of k)) := inferInstanceAs
    (LocallyOfFiniteType X.toOver.hom)
  have : GeometricallyIntegral (X.toOver.left ↘ Spec (.of k)) := X.geometricallyIntegral
  let E := X.toOver.left.functionField
  let η : SAV.spec k E ⟶ X.toOver :=
    Over.homMk (X.toOver.left.fromSpecStalk (genericPoint X.toOver.left))
      (X.toOver.left.fromSpecStalk_genericPoint_comp_over k)
  have hE : TauCeti.IsFunctionField k E :=
    (isFunctionField_functionField_iff (X := X.toOver.left) k).mpr X.dim_eq_one
  have hconst : IsIntegrallyClosedIn k E := by
    exact isIntegrallyClosedIn_functionField_of_geometricallyIntegral
  refine ⟨E, inferInstance, inferInstance, η,
    ⟨IntermediateField.fg_top_iff.mpr inferInstance, hE.trdeg_eq_one,
      (TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hconst)⟩, ?_, ?_⟩
  · change Flat (X.toOver.left.fromSpecStalk (genericPoint X.toOver.left))
    infer_instance
  · change Mono (X.toOver.left.fromSpecStalk (genericPoint X.toOver.left))
    infer_instance

end SectionConjecture
