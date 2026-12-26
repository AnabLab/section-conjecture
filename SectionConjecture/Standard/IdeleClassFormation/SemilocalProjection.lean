import SectionConjecture.NumberField.SemilocalPadic
import SectionConjecture.Ported.TauCeti.NumberField.LocalGlobal.Semilocal.FiniteAdele
import SectionConjecture.Ported.TauCeti.NumberField.LocalGlobal.Semilocal.InfiniteProduct
import SectionConjecture.Standard.IdeleClassFormation.UnitComparison

/-!
# Projection from full adèles to S-adèles

Over a number field E the factors of the adèles above p identify with E ⊗ ℚ_p,
and the infinite factors with E ⊗ ℝ. These are precisely the factors used for
`SAdeleRing`. The projection is natural under extensions and isomorphisms of
number fields and carries the diagonal embedding to the S-adèle diagonal.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain HeightOneSpectrum TauCeti TauCeti.GlobalNumberFields
open scoped TensorProduct AdicCompletionExtension

attribute [local instance] fact_prime_of_mem_filter_prime

variable {E L : Type} [Field E] [Field L] [CharZero E] [CharZero L] (S : Finset ℕ)

/-- Map the field factor of every tensor product defining an S-adèle. -/
def sAdeleMap (f : E →ₐ[ℚ] L) : SAdeleRing E S →+* SAdeleRing L S :=
  RingHom.prod (RingHom.pi fun p : S.filter Nat.Prime ↦
    (Algebra.TensorProduct.map f (AlgHom.id ℚ ℚ_[p])).toRingHom.comp
      ((Pi.evalRingHom _ p).comp (RingHom.fst _ _)))
    ((Algebra.TensorProduct.map f (AlgHom.id ℚ ℝ)).toRingHom.comp (RingHom.snd _ _))

/-- Changing the field of an S-adèle respects the diagonal. -/
@[simp]
theorem sAdeleMap_diag (f : E →ₐ[ℚ] L) (x : E) :
    sAdeleMap S f (sAdeleDiag E S x) = sAdeleDiag L S (f x) := by
  apply Prod.ext
  · funext p
    change Algebra.TensorProduct.map f (AlgHom.id ℚ ℚ_[p]) (x ⊗ₜ[ℚ] 1) = _
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  · change Algebra.TensorProduct.map f (AlgHom.id ℚ ℝ) (x ⊗ₜ[ℚ] 1) = _
    rw [Algebra.TensorProduct.map_tmul]
    rfl

private theorem tensorMap_comp {M A : Type} [Field M] [CharZero M] [CommRing A] [Algebra ℚ A]
    (f : E →ₐ[ℚ] L) (g : L →ₐ[ℚ] M) (z : E ⊗[ℚ] A) :
    Algebra.TensorProduct.map g (AlgHom.id ℚ A) (Algebra.TensorProduct.map f (AlgHom.id ℚ A) z) =
      Algebra.TensorProduct.map (g.comp f) (AlgHom.id ℚ A) z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul _ _ => rfl

/-- Extension of S-adèles composes along field towers. -/
theorem sAdeleMap_comp {M : Type} [Field M] [CharZero M] (g : L →ₐ[ℚ] M) (f : E →ₐ[ℚ] L)
    (z : SAdeleRing E S) :
    sAdeleMap S g (sAdeleMap S f z) = sAdeleMap S (g.comp f) z :=
  Prod.ext (funext fun p ↦ tensorMap_comp f g (z.1 p)) (tensorMap_comp f g z.2)

/-- Extension of S-adèles along a field embedding is injective. -/
theorem sAdeleMap_injective (f : E →ₐ[ℚ] L) : Function.Injective (sAdeleMap S f) := by
  have hi {A : Type} [CommRing A] [Algebra ℚ A] :
      Function.Injective (Algebra.TensorProduct.map f (AlgHom.id ℚ A)) :=
    Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap f.injective
  intro a b h
  exact Prod.ext (funext fun p ↦ hi (A := ℚ_[p]) (congrArg (fun z ↦ z.1 p) h))
    (hi (A := ℝ) (congrArg Prod.snd h))

section Flip

variable {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

variable (E) in
/-- Write a semilocal tensor with the field of global elements on the left and
the chosen model of the local field on the right. -/
def semilocalFlip (e : A ≃ₐ[ℚ] B) : A ⊗[ℚ] E ≃ₐ[ℚ] E ⊗[ℚ] B :=
  (Algebra.TensorProduct.comm ℚ A E).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl e)

/-- The factor switch on a pure tensor. -/
@[simp]
theorem semilocalFlip_tmul (e : A ≃ₐ[ℚ] B) (a : A) (x : E) :
    semilocalFlip E e (a ⊗ₜ[ℚ] x) = x ⊗ₜ[ℚ] e a := rfl

private theorem semilocalFlip_apply (e : A ≃ₐ[ℚ] B) (z : A ⊗[ℚ] E) :
    (semilocalFlip E e).toRingHom z = semilocalFlip E e z := rfl

/-- Switching the factors commutes with a map on the number field. -/
theorem semilocalFlip_map (e : A ≃ₐ[ℚ] B) (f : E →ₐ[ℚ] L) (z : A ⊗[ℚ] E) :
    semilocalFlip L e (Algebra.TensorProduct.map (AlgHom.id A A) f z) =
      Algebra.TensorProduct.map f (AlgHom.id ℚ B) (semilocalFlip E e z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x => rfl

end Flip

section NumberField

variable (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L]

open Semilocal in
/-- Project the finite adèles to the tensor factor at the rational prime p. -/
def finiteAdeleProjection (p : ℕ) [Fact p.Prime] :
    FiniteAdeleRing (𝓞 E) E →+* E ⊗[ℚ] ℚ_[p] :=
  letI : Algebra ℚ ((padicPrime p).adicCompletion ℚ) :=
    @instAlgebraAdicCompletion (𝓞 ℚ) _ _ ℚ ℚ _ _ _ _ (padicPrime p) (Algebra.id ℚ)
  (semilocalFlip E (Padic.adicCompletionEquiv (𝓞 ℚ) (natPrime p)).toAlgEquiv.symm).toRingHom.comp
    (finiteAdeleSemilocalHom E (padicPrime p))

/-- Project the infinite adèles to the real tensor factor. -/
def infiniteAdeleProjection : InfiniteAdeleRing E →+* E ⊗[ℚ] ℝ :=
  (semilocalFlip E (InfinitePlace.Completion.ringEquivRealOfIsReal
    Rat.isReal_infinitePlace).toRatAlgEquiv).toRingHom.comp
    (infiniteAdeleSemilocalHom E Rat.infinitePlace)

/-- Forget the factors of the full adèles outside S and infinity. -/
def adeleProjection : AdeleRing (𝓞 E) E →+* SAdeleRing E S :=
  RingHom.prod (RingHom.pi fun p : S.filter Nat.Prime ↦
    (finiteAdeleProjection E p).comp (RingHom.snd _ _))
    ((infiniteAdeleProjection E).comp (RingHom.fst _ _))

/-- The projection carries diagonal elements to diagonal S-adèles. -/
theorem adeleProjection_diagonal (x : E) :
    adeleProjection S E (algebraMap E _ x) = sAdeleDiag E S x := by
  apply Prod.ext
  · funext p
    change finiteAdeleProjection E p (algebraMap E _ x) = x ⊗ₜ[ℚ] 1
    simp only [finiteAdeleProjection, RingHom.comp_apply, semilocalFlip_apply,
      finiteAdeleSemilocalHom_algebraMap, semilocalFlip_tmul, map_one]
  · change infiniteAdeleProjection E (algebraMap E _ x) = x ⊗ₜ[ℚ] 1
    simp only [infiniteAdeleProjection, RingHom.comp_apply, semilocalFlip_apply,
      infiniteAdeleSemilocalHom_algebraMap, semilocalFlip_tmul, map_one]

/-- Projection is compatible with extension of adèles in a tower. -/
theorem adeleProjection_extension [Algebra E L] (a : AdeleRing (𝓞 E) E) :
    adeleProjection S L (adeleExtension (𝓞 E) E (𝓞 L) L a) =
      sAdeleMap S (algebraMap E L).toRatAlgHom (adeleProjection S E a) := by
  apply Prod.ext
  · funext p
    change finiteAdeleProjection L p (finiteAdeleExtension (𝓞 E) E (𝓞 L) L a.2) =
      Algebra.TensorProduct.map (algebraMap E L).toRatAlgHom (AlgHom.id ℚ ℚ_[p])
        (finiteAdeleProjection E p a.2)
    simp only [finiteAdeleProjection, RingHom.comp_apply, semilocalFlip_apply,
      finiteAdeleSemilocalHom_finiteAdeleExtension, semilocalFlip_map]
    rfl
  · change infiniteAdeleProjection L (infiniteAdeleExtension E L a.1) =
      Algebra.TensorProduct.map (algebraMap E L).toRatAlgHom (AlgHom.id ℚ ℝ)
        (infiniteAdeleProjection E a.1)
    simp only [infiniteAdeleProjection, RingHom.comp_apply, semilocalFlip_apply,
      infiniteAdeleSemilocalHom_infiniteAdeleExtension, semilocalFlip_map]
    rfl

variable {E L} in
/-- Projection commutes with transport of adèles by a field isomorphism. -/
theorem adeleProjection_equiv (e : E ≃+* L) (a : AdeleRing (𝓞 E) E) :
    adeleProjection S L (adeleEquiv E L e a) =
      sAdeleMap S e.toRatAlgEquiv.toAlgHom (adeleProjection S E a) := by
  apply Prod.ext
  · funext p
    change finiteAdeleProjection L p (finiteAdeleEquiv E L e a.2) =
      Algebra.TensorProduct.map e.toRatAlgEquiv.toAlgHom (AlgHom.id ℚ ℚ_[p])
        (finiteAdeleProjection E p a.2)
    simp only [finiteAdeleProjection, RingHom.comp_apply, semilocalFlip_apply]
    let : Algebra ℚ ((Semilocal.padicPrime p).adicCompletion ℚ) :=
      @instAlgebraAdicCompletion (𝓞 ℚ) _ _ ℚ ℚ _ _ _ _ (Semilocal.padicPrime p) (Algebra.id ℚ)
    erw [finiteAdeleSemilocalHom_finiteAdeleEquiv _ e.toRatAlgEquiv, semilocalFlip_map]
  · change infiniteAdeleProjection L (infiniteAdeleEquiv E L e a.1) =
      Algebra.TensorProduct.map e.toRatAlgEquiv.toAlgHom (AlgHom.id ℚ ℝ)
        (infiniteAdeleProjection E a.1)
    simp only [infiniteAdeleProjection, RingHom.comp_apply, semilocalFlip_apply]
    erw [infiniteAdeleSemilocalHom_infiniteAdeleEquiv _ e.toRatAlgEquiv, semilocalFlip_map]

end NumberField

end SectionConjecture.Standard
