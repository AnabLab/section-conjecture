import SectionConjecture.Standard.IdeleClassFormation.GaloisClosure
import SectionConjecture.Standard.IdeleClassFormation.SemilocalProjection

/-!
# Changing closure in the coefficients of S-idèles

On S-adèles apply the given isomorphism on the global tensor factor. The
diagonal and the Galois action are compatible with this operation. The same
isomorphism carries S-units to S-units by preservation of integrality.
-/

noncomputable section

namespace SectionConjecture.Standard

open PartI TauCeti
open scoped TensorProduct

attribute [local instance] fact_prime_of_mem_filter_prime

variable {K A B : Type} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
    [CharZero A] [CharZero B] (e : A ≃ₐ[K] B) (S : Finset ℕ)

private theorem sAdeleMap_id (x : SAdeleRing A S) : sAdeleMap S (AlgHom.id ℚ A) x = x := by
  have h {L : Type} [CommRing L] [Algebra ℚ L] (z : A ⊗[ℚ] L) :
      Algebra.TensorProduct.map (AlgHom.id ℚ A) (AlgHom.id ℚ L) z = z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, hx, hy]
    | tmul _ _ => rfl
  exact Prod.ext (funext fun p ↦ h (x.1 p)) (h x.2)

private theorem sAdeleMap_leftInverse (x : SAdeleRing A S) :
    sAdeleMap S e.symm.toRingHom.toRatAlgHom (sAdeleMap S e.toRingHom.toRatAlgHom x) = x := by
  rw [sAdeleMap_comp]
  have h : e.symm.toRingHom.toRatAlgHom.comp e.toRingHom.toRatAlgHom = AlgHom.id ℚ A :=
    AlgHom.ext fun _ ↦ e.symm_apply_apply _
  rw [h, sAdeleMap_id]

/-- The isomorphism of S-adèles induced by a change of closure. -/
def closureAdeleEquiv : SAdeleRing A S ≃+* SAdeleRing B S :=
  { sAdeleMap S e.toRingHom.toRatAlgHom with
    invFun := sAdeleMap S e.symm.toRingHom.toRatAlgHom
    left_inv := sAdeleMap_leftInverse e S
    right_inv := sAdeleMap_leftInverse e.symm S }

private theorem closureAdeleEquiv_smul (g : Gal(A/K)) (x : SAdeleRing B S) :
    closureAdeleEquiv e.symm S (e.autCongr g • x) = g • closureAdeleEquiv e.symm S x := by
  have h {L : Type} [CommRing L] [Algebra ℚ L] (z : B ⊗[ℚ] L) :
      Algebra.TensorProduct.map e.symm.toRingHom.toRatAlgHom (AlgHom.id ℚ L)
          (tensorGal K L (e.autCongr g) z) =
        tensorGal K L g
          (Algebra.TensorProduct.map e.symm.toRingHom.toRatAlgHom (AlgHom.id ℚ L) z) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul b l => exact congrArg (· ⊗ₜ[ℚ] l) (e.symm_apply_apply (g (e.symm b)))
  exact Prod.ext (funext fun p ↦ h (x.1 p)) (h x.2)

/-- Transport the S-idèle coefficient group on units of the S-adèles. -/
def closureIdeleEquiv : IdeleCoeff A S ≃+ IdeleCoeff B S :=
  (Units.mapEquiv (closureAdeleEquiv e S).toMulEquiv).toAdditive

/-- Conjugation on Galois groups intertwines the two actions on idèles. -/
theorem closureIdeleEquiv_smul (g : Gal(A/K)) (x : IdeleCoeff B S) :
    closureIdeleEquiv e.symm S (e.autCongr g • x) = g • closureIdeleEquiv e.symm S x :=
  Additive.toMul.injective (Units.ext (closureAdeleEquiv_smul e S g _))

omit [CharZero A] [CharZero B] in
private theorem map_mem_sUnits_closure {u : Aˣ} (hu : u ∈ sUnits A S) :
    Units.map e.toMonoidHom u ∈ sUnits B S := by
  obtain ⟨k, h, h'⟩ := hu
  refine ⟨k, ?_, ?_⟩
  · simpa using h.map e.toRingHom.toIntAlgHom
  · simpa using h'.map e.toRingHom.toIntAlgHom

private def closureUnitEquivMul : sUnits A S ≃* sUnits B S where
  toFun x := ⟨Units.map e.toMonoidHom x.val, map_mem_sUnits_closure e S x.property⟩
  invFun x := ⟨Units.map e.symm.toMonoidHom x.val, map_mem_sUnits_closure e.symm S x.property⟩
  left_inv _ := Subtype.ext (Units.ext (e.symm_apply_apply _))
  right_inv _ := Subtype.ext (Units.ext (e.apply_symm_apply _))
  map_mul' _ _ := Subtype.ext (map_mul (Units.map e.toMonoidHom) _ _)

/-- Change of algebraic closure on the group of S-units. -/
def closureUnitEquiv : SUnitCoeff A S ≃+ SUnitCoeff B S :=
  (closureUnitEquivMul e S).toAdditive

omit [CharZero A] [CharZero B] in
/-- Conjugation on Galois groups intertwines the two actions on S-units. -/
theorem closureUnitEquiv_smul (g : Gal(A/K)) (u : SUnitCoeff B S) :
    closureUnitEquiv e.symm S (e.autCongr g • u) = g • closureUnitEquiv e.symm S u := by
  apply Additive.toMul.injective
  exact Subtype.ext (Units.ext (e.symm_apply_apply _))

/-- The diagonal map of S-units is compatible with a change of closure. -/
theorem closureIdeleEquiv_diagonal (u : SUnitCoeff A S) :
    closureIdeleEquiv e S (sUnitsToIdeles A S K u) =
      sUnitsToIdeles B S K (closureUnitEquiv e S u) := by
  apply Additive.toMul.injective
  apply Units.ext
  exact sAdeleMap_diag S e.toRingHom.toRatAlgHom _

end SectionConjecture.Standard
