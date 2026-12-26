/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BrBaseChange

/-!
# The relative Brauer group as the kernel of base change

`mem_range_relBrInfl_iff_brBaseChange_eq_zero` is ported from
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/BaseChange.lean` at TauCeti revision
`a902a033f1a28b2ffdb026083f09cf49c24b80f6`. `range_relBrInfl_fieldRange` is the private lemma of
the same name in `SectionConjecture/Ported/TauCeti/LocalCohomology/FiniteLayer.lean`, made public.

For a finite normal extension `L/K` embedded in `Kˢ` by `σ`, a class of `Br K` is inflated from
`H²(Gal(L/K), Lˣ)` exactly when its base change to `L` vanishes, and the classes inflated from `L`
are those inflated from the image `σ(L) ⊆ Kˢ`.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  [Normal K L] (σ : L →ₐ[K] SeparableClosure K)

/-- **The relative Brauer group is the kernel of base change.** For a finite normal extension
`L/K`, embedded in `Kˢ` by `σ`, a class of `Br K` is inflated from `H²(Gal(L/K), Lˣ)` exactly when
its base change to `L` vanishes: `Br(L/K) = ker(Br K → Br L)`. -/
theorem mem_range_relBrInfl_iff_brBaseChange_eq_zero (x : Br K) :
    x ∈ (relBrInfl K L σ).range ↔ brBaseChange K L x = 0 := by
  obtain ⟨E, _, _, y, rfl⟩ := exists_relBrInfl_eq x
  -- Both `E` and `L` embed in the compositum `M = E · σ(L)` inside `Kˢ`, finite normal over `K`.
  have : FiniteDimensional K σ.fieldRange := σ.equivFieldRange.toLinearEquiv.finiteDimensional
  have : Normal K σ.fieldRange := Normal.of_algEquiv σ.equivFieldRange
  set M : IntermediateField K (SeparableClosure K) := E ⊔ σ.fieldRange
  let : Algebra E M := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  let : Algebra L M :=
    ((IntermediateField.inclusion le_sup_right).comp σ.equivFieldRange.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower K E M := .of_algebraMap_eq fun c ↦ (AlgHom.commutes _ c).symm
  have : IsScalarTower K L M := .of_algebraMap_eq fun c ↦ (AlgHom.commutes _ c).symm
  have : Algebra.IsSeparable L M := Algebra.isSeparable_tower_top_of_isSeparable K L M
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  have : Normal L M := Normal.tower_top_of_normal K L M
  -- Read through `M`, the embeddings of `E` and `L` are the given ones.
  have hE : M.val.comp (IsScalarTower.toAlgHom K E M) = E.val := AlgHom.ext fun _ ↦ rfl
  have hL : M.val.comp (IsScalarTower.toAlgHom K L M) = σ := AlgHom.ext fun _ ↦ rfl
  -- Both conditions say that the image of `y` in `H²(Gal(M/L), Mˣ)` vanishes.
  have hsplit := relBrInfl_mem_range_relBrInfl_iff K E L M M.val y
  rw [hE, hL] at hsplit
  rw [hsplit, brBaseChange_relBrInfl K L E M E.val (IsSepClosed.lift : M →ₐ[L] SeparableClosure L),
    map_eq_zero_iff _ (relBrInfl_injective L M _)]

/-- Passing from an extension to its image in the separable closure does not change the subgroup
of split classes. -/
theorem range_relBrInfl_fieldRange [FiniteDimensional K σ.fieldRange] [Normal K σ.fieldRange] :
    (relBrInfl K L σ).range = (relBrInfl K σ.fieldRange σ.fieldRange.val).range := by
  have hr (M : Type) [Field M] [Algebra K M] [FiniteDimensional K M] [Normal K M]
      (τ : M →ₐ[K] SeparableClosure K) :
      (relBrInfl K M τ).range = (brLevelInfl (galoisOpenNormalSubgroup K M τ)).range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨relBrLevelEquiv K M τ y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(relBrLevelEquiv K M τ).symm y, by
        rw [relBrInfl_apply, AddEquiv.apply_symm_apply]⟩
  have hU : galoisOpenNormalSubgroup K L σ =
      galoisOpenNormalSubgroup K σ.fieldRange σ.fieldRange.val := by
    apply OpenNormalSubgroup.toSubgroup_injective
    dsimp only
    rw [galoisOpenNormalSubgroup_toSubgroup, galoisOpenNormalSubgroup_toSubgroup,
      IntermediateField.fieldRange_val]
  rw [hr, hr, hU]

end TauCeti.ClassFieldTheory
