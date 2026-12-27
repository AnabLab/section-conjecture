import SectionConjecture.Standard.IdeleClassFormation.CompletionComponent
import SectionConjecture.Standard.IdeleClassFormation.CompletionInvariant
import SectionConjecture.Standard.IdeleClassFormation.ExplicitPlace
import SectionConjecture.Standard.IdeleClassFormation.SupportedSum

/-!
# Transporting the place map to the completion

For a K-embedding of L into K_v preserving the given ℚ_p-action, restriction
to L followed by Brauer base change to K_v computes the localization of the
supported lift. This uses the actual embedding of the global closure into the
chosen local closure.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain HeightOneSpectrum Semilocal PartI TauCeti
  TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped TensorProduct AdicCompletionExtension

attribute [local instance] fact_prime_of_mem_filter_prime

private theorem brBaseChange_explicit {A B : Type} [Field A] [Field B] [Algebra A B]
    (ψ : SeparableClosure A →ₐ[A] SeparableClosure B)
    (x : H2 (AbsoluteGaloisGroup A) (UnitsCoeff A)) :
    brBaseChange A B (unitsRepH2Equiv A x) =
      unitsRepH2Equiv B (explicitMap2 (AbsoluteGaloisGroup A) (UnitsCoeff A)
        (AbsoluteGaloisGroup B) (UnitsCoeff B) (absoluteGaloisGroupMap ψ)
        (unitsCoeffBaseChange ψ) continuous_of_discreteTopology
        (unitsCoeffBaseChange_smul ψ) x) := by
  rw [brBaseChange_apply A B ψ, AddEquiv.symm_apply_apply]

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [CharZero L] [Algebra K L]
  (ι : SeparableClosure K →ₐ[K] AlgebraicClosure L)

/-- Read a chosen embedding as an embedding of separable closures. -/
def placeSepEmbedding : SeparableClosure K →ₐ[K] SeparableClosure L :=
  ((sepClosureEquivAlgClosure L).symm.toAlgHom.restrictScalars K).comp ι

local notation "r" => absoluteGaloisGroupRestrictEquiv L

/-- Restriction via the chosen embedding agrees with the decomposition map. -/
theorem absoluteGaloisGroupMap_placeSepEmbedding (g : AbsoluteGaloisGroup L) :
    absoluteGaloisGroupMap (placeSepEmbedding ι) g = decompHom ι ((r).symm g) := by
  apply (absoluteGaloisGroupMap_eq_iff _).mpr
  intro x
  change g ((sepClosureEquivAlgClosure L).symm (ι x)) =
    (sepClosureEquivAlgClosure L).symm (ι (decompHom ι ((r).symm g) x))
  rw [decompHom_spec]
  have h := sepClosureEquivAlgClosure_symm_apply_smul L ((r).symm g) (ι x)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact h.symm

variable {S : Finset ℕ} {p : S.filter Nat.Prime} [Algebra ℚ_[p] L] (v : placesOverPrime K p)

local notation "V" => v.val.adicCompletion K
local notation "G" => GalS K (SeparableClosure K) S
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "Jₛ" => FixedPoints.addSubgroup Nₛ (IdeleCoeff (SeparableClosure K) S)

variable [ContinuousSMul (GalS K (SeparableClosure K) S)
  (FixedPoints.addSubgroup (ramKernel K (SeparableClosure K) S)
    (IdeleCoeff (SeparableClosure K) S))]

section

variable
  [Algebra L (v.val.adicCompletion K)] [IsScalarTower K L (v.val.adicCompletion K)]
  (hv : ∀ a : ℚ_[p], algebraMap L (v.val.adicCompletion K) (algebraMap ℚ_[p] L a) =
    padicToCompletion p K v a)
  (ρ : SeparableClosure L →ₐ[L] SeparableClosure (v.val.adicCompletion K))

local notation "τ" => compSeparableClosure (placeSepEmbedding ι) ρ

include hv

omit [ContinuousSMul G Jₛ] in
private theorem transport_tensorPlace (x : SeparableClosure K ⊗[ℚ] ℚ_[p]) :
    ρ ((sepClosureEquivAlgClosure L).symm (tensorPlace K (SeparableClosure K) S p L ι x)) =
      completionTensorPlace v τ x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul b a =>
    rw [tensorPlace, Algebra.TensorProduct.lift_tmul, completionTensorPlace,
      Algebra.TensorProduct.productMap_apply_tmul, map_mul, map_mul]
    refine congrArg₂ (· * ·) rfl ?_
    change ρ ((sepClosureEquivAlgClosure L).symm (algebraMap ℚ_[p] (AlgebraicClosure L) a)) =
      algebraMap V (SeparableClosure V) (padicToCompletion p K v a)
    rw [IsScalarTower.algebraMap_apply ℚ_[p] L (AlgebraicClosure L), AlgEquiv.commutes,
      AlgHom.commutes, IsScalarTower.algebraMap_apply L V (SeparableClosure V), hv]

omit [ContinuousSMul G Jₛ] in
private theorem transport_idelePlace (x : Jₛ) :
    unitsCoeffBaseChange ρ (idelePlace K (SeparableClosure K) S p L ι x.val) =
      ideleCoeffComponent τ (extendIdelesS K S x).val.val := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [ideleCoeffComponent_extendIdelesS v τ]
  exact transport_tensorPlace ι v hv ρ _

/-- The restriction to the given model, followed by Brauer base change,
is localization of the supported lift at the associated place. -/
theorem brBaseChange_resPlace (x : H2 G Jₛ) :
    brBaseChange L V
      (resPlace K (SeparableClosure K) S p L ι (explicitH2AddEquivContinuousCohomology G Jₛ x)) =
      ideleBrLocalization v.val (supportedIdeleMap K S x) := by
  let ψ : SeparableClosure L →ₐ[L] SeparableClosure V := IsSepClosed.lift
  let σ := compSeparableClosure (placeSepEmbedding ι) ψ
  refine Eq.trans ?_ (ideleBrLocalization_apply σ (supportedIdeleMap K S x)).symm
  refine (congrArg (brBaseChange L V)
    (resPlace_explicit K (SeparableClosure K) S p L ι x)).trans ?_
  refine (brBaseChange_explicit ψ (explicitResPlace K (SeparableClosure K) S p L ι x)).trans ?_
  apply congrArg (unitsRepH2Equiv V)
  have h (g : AbsoluteGaloisGroup V) : absoluteGaloisGroupMap σ g =
      decompHom ι ((r).symm (absoluteGaloisGroupMap ψ g)) :=
    (absoluteGaloisGroupMap_absoluteGaloisGroupMap (placeSepEmbedding ι) ψ σ
      (fun _ ↦ rfl) g).symm.trans (absoluteGaloisGroupMap_placeSepEmbedding ι _)
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    simp only [explicitResPlace, supportedIdeleMap, AddMonoidHom.comp_apply,
      absoluteIdeleMap, explicitCoeff2_eq_explicitMap2]
    refine congrArg _ (Subtype.ext (funext fun ⟨g, g'⟩ ↦ ?_))
    simp only [cocyclesMap2_apply, h]
    exact transport_idelePlace ι v hv ψ _

end

/-- The local invariant on the given model computes exactly the summand
attached to its place in the supported sum. -/
theorem completionInvariant_resPlace (e : L ≃ₐ[K] V)
    (he : ∀ a : ℚ_[p], e (algebraMap ℚ_[p] L a) = padicToCompletion p K v a)
    (x : H2 G Jₛ) :
    completionInvariant e.toRingEquiv
      (resPlace K (SeparableClosure K) S p L ι (explicitH2AddEquivContinuousCohomology G Jₛ x)) =
      invMap V (ideleBrLocalization v.val (supportedIdeleMap K S x)) := by
  let := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower K L V := .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  exact congrArg (invMap V) (brBaseChange_resPlace ι v he x)

end SectionConjecture.Standard
