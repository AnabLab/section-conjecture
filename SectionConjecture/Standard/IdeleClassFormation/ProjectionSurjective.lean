import SectionConjecture.Standard.IdeleClassFormation.FiniteProjection
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Surjectivity of the projection to the S-idèles

An S-idèle fixed by the inertia groups outside S and its inverse descend to one
finite Galois layer fixed by those groups. To see this, take an open normal subgroup
fixing the idèle, enlarge it by the ramification kernel and use the coefficients of
each tensor with respect to a basis of the completion. Lifting the result in this
finite layer gives surjectivity of the comparison on idèles.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField PartI TauCeti TauCeti.ClassFieldTheory
open scoped TensorProduct
attribute [local instance] fact_prime_of_mem_filter_prime

variable {K : Type} [Field K] [NumberField K]

local notation "Ω" => IntermediateField K (SeparableClosure K)
local notation "Γ" => AbsoluteGaloisGroup K

section Tensor

variable {A : Type} [CommRing A] [Algebra ℚ A]

private theorem tensorGal_coeff {ι : Type} [DecidableEq ι] (b : Module.Basis ι ℚ A) (i : ι)
    (x : SeparableClosure K ⊗[ℚ] A) (σ : Γ) :
    TensorProduct.equivFinsuppOfBasisRight b (tensorGal K A σ x) i =
      σ (TensorProduct.equivFinsuppOfBasisRight b x i) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy,
      map_add]
  | tmul a y =>
    rw [tensorGal_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    exact (map_smul σ.toRingEquiv.toRatAlgEquiv.toLinearEquiv _ _).symm

/-- If Gal(Kˢ/E) fixes a tensor, its field coefficients descend to E. -/
theorem tensor_descent (E : Ω) (x : SeparableClosure K ⊗[ℚ] A)
    (hx : ∀ σ ∈ E.fixingSubgroup, tensorGal K A σ x = x) :
    ∃ y : E ⊗[ℚ] A, Algebra.TensorProduct.map (algebraMap E (SeparableClosure K)).toRatAlgHom
      (AlgHom.id ℚ A) y = x := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ A
  let c := TensorProduct.equivFinsuppOfBasisRight b x
  have hc (i) : c i ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    change σ (TensorProduct.equivFinsuppOfBasisRight b x i) = _
    rw [← tensorGal_coeff, hx σ hσ]
  refine ⟨∑ i ∈ c.support, (⟨c i, hc i⟩ : E) ⊗ₜ[ℚ] b i, ?_⟩
  conv =>
    rhs
    rw [← (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply x,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  simp only [Finsupp.sum, map_sum, Algebra.TensorProduct.map_tmul]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

end Tensor

variable (S : Finset ℕ)
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "Jₛ" => IdeleCoeff (SeparableClosure K) S

/-- The S-adèles over E are the elements fixed by Gal(Kˢ/E). -/
theorem sAdele_descent (E : Ω) (x : SAdeleRing (SeparableClosure K) S)
    (hx : ∀ σ ∈ E.fixingSubgroup, σ • x = x) :
    ∃ y : SAdeleRing E S, sAdeleMap S (algebraMap E (SeparableClosure K)).toRatAlgHom y = x := by
  choose a ha using fun p : S.filter Nat.Prime ↦ tensor_descent E (x.1 p) fun σ hσ ↦
    congrArg (fun z : SAdeleRing (SeparableClosure K) S ↦ z.1 p) (hx σ hσ)
  obtain ⟨b, hb⟩ := tensor_descent E x.2 fun σ hσ ↦ congrArg Prod.snd (hx σ hσ)
  exact ⟨(a, b), Prod.ext (funext ha) hb⟩

/-- An S-idèle fixed by Gal(Kˢ/E) comes from an S-idèle over E. -/
theorem sIdele_descent (E : Ω) (x : IdeleCoeff (SeparableClosure K) S)
    (hx : ∀ σ ∈ E.fixingSubgroup, σ • x = x) :
    ∃ y : (SAdeleRing E S)ˣ,
      Units.map (sAdeleMap S (algebraMap E (SeparableClosure K)).toRatAlgHom).toMonoidHom y =
        Additive.toMul x := by
  let u : (SAdeleRing (SeparableClosure K) S)ˣ := Additive.toMul x
  obtain ⟨a, ha⟩ := sAdele_descent S E u.val fun σ hσ ↦
    congrArg (fun z : Jₛ ↦ ((Additive.toMul z : (SAdeleRing (SeparableClosure K) S)ˣ)).val)
      (hx σ hσ)
  obtain ⟨b, hb⟩ := sAdele_descent S E u.inv fun σ hσ ↦
    congrArg (fun z : Jₛ ↦ ((Additive.toMul z : (SAdeleRing (SeparableClosure K) S)ˣ)).inv)
      (hx σ hσ)
  have hab : a * b = 1 := by
    apply sAdeleMap_injective S (algebraMap E (SeparableClosure K)).toRatAlgHom
    rw [map_mul, map_one, ha, hb, u.val_inv]
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, Units.ext ha⟩

/-- Every fixed S-idèle is defined over a finite Galois subfield unramified
outside S. -/
theorem exists_sIdele_layer (x : FixedPoints.addSubgroup Nₛ Jₛ) :
    ∃ (E : Ω) (_ : NumberField E) (_ : IsGalois K E), Nₛ ≤ E.fixingSubgroup ∧
      ∃ y : (SAdeleRing E S)ˣ,
        Units.map (sAdeleMap S (algebraMap E (SeparableClosure K)).toRatAlgHom).toMonoidHom y =
          Additive.toMul x.1 := by
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_smul_eq_self (G := Γ) (x : Jₛ)
  let V : OpenNormalSubgroup Γ :=
    { toSubgroup := U.toSubgroup ⊔ Nₛ
      isOpen' := Subgroup.isOpen_mono le_sup_left U.toOpenSubgroup.isOpen }
  have hV : V.toSubgroup ≤ MulAction.stabilizer Γ (x : Jₛ) :=
    sup_le (fun σ hσ ↦ hU σ hσ) (fun σ hσ ↦ x.2 ⟨σ, hσ⟩)
  refine ⟨classField K V, inferInstance, inferInstance, ?_, sIdele_descent S _ _ ?_⟩
  · rw [fixingSubgroup_classField]
    exact le_sup_right
  · rw [fixingSubgroup_classField]
    exact fun _ hσ ↦ hV hσ

variable (K)

open TauCeti.GlobalNumberFields Semilocal in
/-- The lift can be chosen to have all components outside S equal to one in
a single finite layer. -/
theorem exists_restrictedProjection_lift (x : FixedPoints.addSubgroup Nₛ Jₛ) :
    ∃ y : restrictedIdeles (S : Set ℕ) (placesAboveS K S), restrictedProjection K S y = x ∧
      ∃ (E : Ω) (_ : NumberField E) (a : IdeleGroup (𝓞 E) E),
        ideleCoeffOfIntermediateField K E (.ofMul a) = y.val.val ∧
        ∀ v ∉ placesAboveS ℚ S, finiteIdeleSemilocalHom E v
          (IdeleGroup.toFiniteIdele (𝓞 E) E a) = 1 := by
  obtain ⟨E, _, _, hE, y, hy⟩ := exists_sIdele_layer S x
  obtain ⟨a, ha, hay, hs⟩ := exists_idele_of_projection_with_support S E K y
  let z : FixedPoints.addSubgroup Nₛ (ClassFieldTheory.IdeleCoeff K) :=
    ⟨ideleCoeffOfIntermediateField K E (.ofMul a), fun σ ↦
      smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hE σ.2) a⟩
  refine ⟨⟨z, E, inferInstance, inferInstance, hE, a, ha, rfl⟩,
    Subtype.ext ?_, E, inferInstance, a, rfl, hs⟩
  change ideleProjection K S (ideleCoeffOfIntermediateField K E (.ofMul a)) = x.1
  rw [ideleProjection_of]
  apply Additive.toMul.injective
  rw [← hy, ← hay]
  rfl

/-- Projection to the S-idèles of the maximal extension unramified outside S
is surjective on the restricted idèles. -/
theorem restrictedProjection_surjective : Function.Surjective (restrictedProjection K S) := by
  intro x
  obtain ⟨y, hy, _⟩ := exists_restrictedProjection_lift K S x
  exact ⟨y, hy⟩

end SectionConjecture.Standard
