/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Basis
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# The augmentation subrepresentation of a free-module action

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RepresentationTheory/Augmentation/Basic.lean`.
Includes the augmentation map, its kernel and its short exact sequence.

Over a ring, the coefficient sum is a morphism from the permutation representation to the
trivial representation. When `X` is nonempty its kernel inclusion gives the short exact sequence
`0 → ker(sum) → k[X] → k → 0`, whether or not it splits equivariantly.

## Implementation notes

The augmentation is `Module.Basis.sumCoords` for `MonoidAlgebra.basis X k`. This linear map
requires no multiplication on `X`, unlike the ring homomorphism augmenting a monoid algebra.
The two maps agree when `X` is a monoid: both send `single x a` to `a`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.3.
-/

public section

namespace TauCeti

open CategoryTheory

/-! ### The augmentation subrepresentation -/

section Subrep

variable (k : Type*) [Semiring k] (G X : Type*) [Monoid G] [MulAction G X]

/-- The coefficient sum is invariant under the induced action on the free module. -/
@[simp]
theorem sumCoords_basis_ofMulAction (g : G) (v : MonoidAlgebra k X) :
    (MonoidAlgebra.basis X k).sumCoords (Representation.ofMulAction k G X g v) =
      (MonoidAlgebra.basis X k).sumCoords v := by
  have hcoeff : (Representation.ofMulAction k G X g v).coeff =
      Finsupp.mapDomain (g • ·) v.coeff := by
    simp [Representation.ofMulAction_def]
  simp only [Module.Basis.coe_sumCoords, MonoidAlgebra.basis_repr, hcoeff]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- The **augmentation subrepresentation** of `k[X]`: the elements whose coefficients sum to
zero. -/
noncomputable def augmentationSubrepresentation :
    Subrepresentation (Representation.ofMulAction k G X) where
  toSubmodule := LinearMap.ker (MonoidAlgebra.basis X k).sumCoords
  apply_mem_toSubmodule g v hv := by
    simpa only [LinearMap.mem_ker, sumCoords_basis_ofMulAction] using hv

@[simp]
theorem toSubmodule_augmentationSubrepresentation :
    (augmentationSubrepresentation k G X).toSubmodule =
      LinearMap.ker (MonoidAlgebra.basis X k).sumCoords :=
  -- `(rfl)`, not `rfl`: the body of `augmentationSubrepresentation` is not `@[expose]`d, so this
  -- must not be inferred `@[defeq]`.
  (rfl)

variable {k G X}

@[simp]
theorem mem_augmentationSubrepresentation_iff {v : MonoidAlgebra k X} :
    v ∈ augmentationSubrepresentation k G X ↔ (MonoidAlgebra.basis X k).sumCoords v = 0 :=
  Iff.rfl

end Subrep

section AugmentationMap

universe u

variable (k : Type u) [Ring k] (G : Type*) (X : Type u) [Monoid G] [MulAction G X]

/-- The coefficient sum as a morphism from the permutation representation to the trivial
representation on the scalars. -/
noncomputable def permutationAugmentation :
    Rep.ofMulAction k G X ⟶ Rep.trivial k G k :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (MonoidAlgebra.basis X k).sumCoords fun g v => sumCoords_basis_ofMulAction k G X g v

/-- The permutation augmentation evaluates to the sum of the coefficients. -/
@[simp]
theorem permutationAugmentation_apply (v : MonoidAlgebra k X) :
    (permutationAugmentation k G X).hom v = (MonoidAlgebra.basis X k).sumCoords v :=
  (rfl)

/-- Read on coefficients, the permutation augmentation sums the coefficients. -/
theorem forget₂_map_permutationAugmentation :
    (forget₂ (Rep k G) (ModuleCat k)).map (permutationAugmentation k G X) =
      (MonoidAlgebra.coeffLinearEquiv k).toModuleIso.hom ≫
        ModuleCat.ofHom (Finsupp.linearCombination k fun _ ↦ (1 : k)) := by
  refine ModuleCat.hom_ext ((MonoidAlgebra.basis X k).ext fun x ↦ ?_)
  simp only [Rep.forget₂_moduleCat_map, ModuleCat.hom_ofHom, ModuleCat.hom_comp,
    LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
  rw [permutationAugmentation_apply]
  simp

/-- For a nonempty permutation set, augmentation is surjective. -/
instance permutationAugmentation_epi [Nonempty X] : Epi (permutationAugmentation k G X) :=
  (Rep.epi_iff_surjective _).2 (MonoidAlgebra.sumCoords_basis_surjective (k := k) (X := X))

end AugmentationMap

section SubrepRing

variable {k : Type*} [Ring k] {G X : Type*} [Monoid G] [MulAction G X]

/-- A difference of two standard basis vectors has vanishing augmentation. -/
theorem single_sub_single_mem_augmentationSubrepresentation (x y : X) :
    (MonoidAlgebra.single x 1 - MonoidAlgebra.single y 1 : MonoidAlgebra k X) ∈
      augmentationSubrepresentation k G X := by
  rw [mem_augmentationSubrepresentation_iff, map_sub]
  simp

/-- The augmentation subrepresentation on a finite set is finitely generated over any ring. -/
instance [Finite X] :
    Module.Finite k (augmentationSubrepresentation k G X).toSubmodule := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hbot : (augmentationSubrepresentation k G X).toSubmodule = ⊥ :=
      Submodule.eq_bot_iff _ |>.mpr fun v _ =>
        MonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext fun x => isEmptyElim x)
    rw [hbot]
    infer_instance
  · rw [toSubmodule_augmentationSubrepresentation,
      MonoidAlgebra.ker_sumCoords_basis_eq_span k X (Classical.arbitrary X)]
    exact Module.Finite.span_of_finite k (Set.finite_range _)

end SubrepRing

/-! ### The augmentation sequence -/

section Sequence

universe u

variable (k : Type u) [Ring k] (G : Type*) (X : Type u) [Monoid G] [MulAction G X]

/-- The permutation augmentation sequence `ker(sum) → k[X] → k`. -/
noncomputable def permutationAugmentationSequence : ShortComplex (Rep k G) :=
  ShortComplex.mk (Rep.ofHom (augmentationSubrepresentation k G X).subtype)
    (permutationAugmentation k G X) (by
      ext v
      simpa [permutationAugmentation_apply k G X] using
        (mem_augmentationSubrepresentation_iff (k := k) (G := G)).mp v.2)

/-- The permutation augmentation sequence consists of the inclusion and coefficient sum. -/
theorem permutationAugmentationSequence_def :
    permutationAugmentationSequence k G X =
      ShortComplex.mk (Rep.ofHom (augmentationSubrepresentation k G X).subtype)
        (permutationAugmentation k G X) (by
          ext v
          simpa [permutationAugmentation_apply k G X] using
            (mem_augmentationSubrepresentation_iff (k := k) (G := G)).mp v.2) :=
  (rfl)

/-- The first term of the permutation augmentation sequence is the augmentation
subrepresentation. -/
@[simp]
theorem permutationAugmentationSequence_X₁ :
    (permutationAugmentationSequence k G X).X₁ =
      Rep.of (augmentationSubrepresentation k G X).toRepresentation :=
  (rfl)

/-- The middle term of the permutation augmentation sequence is the permutation representation. -/
@[simp]
theorem permutationAugmentationSequence_X₂ :
    (permutationAugmentationSequence k G X).X₂ = Rep.ofMulAction k G X :=
  (rfl)

/-- The last term of the permutation augmentation sequence is the trivial representation on `k`. -/
@[simp]
theorem permutationAugmentationSequence_X₃ :
    (permutationAugmentationSequence k G X).X₃ = Rep.trivial k G k :=
  (rfl)

/-- The first map of the permutation augmentation sequence is the kernel inclusion. -/
@[simp]
theorem permutationAugmentationSequence_f :
    HEq (permutationAugmentationSequence k G X).f
      (Rep.ofHom (augmentationSubrepresentation k G X).subtype) :=
  (HEq.rfl)

/-- The second map of the permutation augmentation sequence is the coefficient sum. -/
@[simp]
theorem permutationAugmentationSequence_g :
    HEq (permutationAugmentationSequence k G X).g (permutationAugmentation k G X) :=
  (HEq.rfl)

/-- The augmentation sequence on a nonempty permutation set is short exact. It need not
split equivariantly when the cardinality of the set is not invertible. -/
theorem permutationAugmentationSequence_shortExact [Nonempty X] :
    (permutationAugmentationSequence k G X).ShortExact := by
  rw [permutationAugmentationSequence_def]
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).2 ?_)
    ((Rep.mono_iff_injective _).2 (augmentationSubrepresentation k G X).subtype_injective)
    (permutationAugmentation_epi k G X)
  intro v
  -- `Function.Exact` hides the range predicate; spell it out to use the kernel membership API.
  change (permutationAugmentation k G X).hom v = 0 ↔
    ∃ w, (augmentationSubrepresentation k G X).subtype w = v
  rw [permutationAugmentation_apply]
  have h := (MonoidAlgebra.basis X k).sumCoords.exact_subtype_ker_map v
  rw [← toSubmodule_augmentationSubrepresentation k G X] at h
  simpa only [Subrepresentation.coe_subtype, Set.mem_range, Submodule.coe_subtype] using h

end Sequence

end TauCeti
