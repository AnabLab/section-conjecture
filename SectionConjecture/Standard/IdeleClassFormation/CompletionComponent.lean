import SectionConjecture.Standard.IdeleClassFormation.CompletionProjection
import SectionConjecture.Standard.IdeleClassFormation.SupportedIdeles

/-!
# Evaluating S-idèles in a completion

For any embedding τ of the separable closure of K into that of K_v, the
component at v of a full idèle can be read on its S-projection by evaluating
the first tensor factor along τ and the second via the map ℚ_p → K_v.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain HeightOneSpectrum Semilocal PartI TauCeti
  TauCeti.ClassFieldTheory
open scoped TensorProduct AdicCompletionExtension

attribute [local instance] fact_prime_of_mem_filter_prime

variable {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
  {p : S.filter Nat.Prime} (v : placesOverPrime K p)

local notation "V" => v.val.adicCompletion K
local notation "J" => ClassFieldTheory.IdeleCoeff K

variable (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.val.adicCompletion K))

/-- Evaluate the p-factor at v with the embedding τ. -/
def completionTensorPlace : SeparableClosure K ⊗[ℚ] ℚ_[p] →ₐ[ℚ] SeparableClosure V :=
  Algebra.TensorProduct.productMap τ.toRingHom.toRatAlgHom
    ((algebraMap V (SeparableClosure V)).comp (padicToCompletion p K v)).toRatAlgHom

private theorem completionTensorPlace_apply (E : IntermediateField K (SeparableClosure K))
    [NumberField E] (x : E ⊗[ℚ] ℚ_[p]) :
    completionTensorPlace v τ
        (Algebra.TensorProduct.map (algebraMap E (SeparableClosure K)).toRatAlgHom
          (AlgHom.id ℚ ℚ_[p]) x) =
      Algebra.TensorProduct.lift (Algebra.ofId _ _)
        (τ.comp (IsScalarTower.toAlgHom K E (SeparableClosure K))) (fun _ _ ↦ .all _ _)
        (completionProjection v E x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul b a =>
    rw [Algebra.TensorProduct.map_tmul, completionTensorPlace,
      Algebra.TensorProduct.productMap_apply_tmul, completionProjection_tmul,
      Algebra.TensorProduct.lift_tmul, mul_comm]
    rfl

private theorem component_at_layer (E : IntermediateField K (SeparableClosure K))
    [NumberField E] (a : IdeleGroup (𝓞 E) E) :
    ((ideleCoeffComponent τ (ideleCoeffOfIntermediateField K E (.ofMul a))).toMul :
      SeparableClosure V) =
      completionTensorPlace v τ ((projectAdeleAt S E a).1 p) := by
  rw [toMul_ideleCoeffComponent_ideleCoeffOfIntermediateField]
  change _ = completionTensorPlace v τ
    (Algebra.TensorProduct.map (algebraMap E (SeparableClosure K)).toRatAlgHom
      (AlgHom.id ℚ ℚ_[p]) (finiteAdeleProjection E p a.val.2))
  rw [completionTensorPlace_apply, completionProjection_finiteAdeleProjection]

/-- Evaluation on the projected idèle agrees with the full component. -/
theorem ideleCoeffComponent_ideleProjection (x : J) :
    ((ideleCoeffComponent τ x).toMul : SeparableClosure V) =
      completionTensorPlace v τ
        ((Additive.toMul (ideleProjection K S x) :
          (SAdeleRing (SeparableClosure K) S)ˣ).val.1 p) := by
  obtain ⟨E, a, rfl⟩ := exists_ideleCoeffOf_eq x
  rw [← ideleCoeffOfIntermediateField_coe, ideleProjection_of]
  exact component_at_layer v τ E a

local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "Jₛ" => FixedPoints.addSubgroup Nₛ (IdeleCoeff (SeparableClosure K) S)

/-- The component of the supported lift is evaluation on the given S-idèle. -/
theorem ideleCoeffComponent_extendIdelesS (x : Jₛ) :
    ((ideleCoeffComponent τ (extendIdelesS K S x).val.val).toMul : SeparableClosure V) =
      completionTensorPlace v τ
        ((Additive.toMul x.val : (SAdeleRing (SeparableClosure K) S)ˣ).val.1 p) := by
  rw [ideleCoeffComponent_ideleProjection v τ]
  have h : ideleProjection K S (extendIdelesS K S x).val.val = x.val :=
    congrArg Subtype.val (restrictedProjection_extendIdelesS K S x)
  rw [h]

end SectionConjecture.Standard
