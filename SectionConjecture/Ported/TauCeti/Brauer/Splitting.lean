/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import SectionConjecture.Ported.TauCeti.GroupCohomology.InflationRestriction
import TauCeti.FieldTheory.Galois.Restriction

/-! # Splitting of relative Brauer classes by restriction

Ported from TauCeti at commit `60d20a3f9e61779462285003ca03dae654693043`.
The source paths are given before each group of declarations.
-/

noncomputable section

open CategoryTheory Limits Rep

universe u

namespace TauCeti

/-! Source: `TauCeti/FieldTheory/GaloisCohomology/Inflation.lean`. -/

section
variable (K L M : Type u) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M] [Normal K L]

/-- Read through `Rep.toAdditive`, `unitsInflationHom K L M` is `Units.map (algebraMap L M)`. -/
private theorem toAdditive_comp_unitsInflationHom :
    Rep.toAdditive (M := Gal(M/K)) (G := Mˣ) ∘ (unitsInflationHom K L M).hom =
      Additive.ofMul ∘ Units.map (algebraMap L M : L →* M) ∘ Additive.toMul ∘
        Rep.toAdditive (M := Gal(L/K)) (G := Lˣ) := by
  ext x
  obtain ⟨a, rfl⟩ := (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm.surjective x
  rw [← ofMul_toMul a, Function.comp_apply, unitsInflationHom_apply]
  simp

end

section
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [Normal K L]

section BaseChange

variable (K' M' : Type u) [Field K'] [Field M'] [Algebra K K'] [Algebra K' M'] [Algebra K M']
  [IsScalarTower K K' M'] [Algebra L M'] [IsScalarTower K L M']

/-- **The units along a base change of Galois extensions**: for `K ⊆ K'` and `L ⊆ M'` with `L/K`
normal and `M'` a `K'`-algebra, the inclusion `Lˣ → M'ˣ` is a morphism of
`Gal(M'/K')`-representations from `Lˣ`, on which `Gal(M'/K')` acts through restriction to `L`, to
`M'ˣ`. Together with the homomorphism `Gal(M'/K') → Gal(L/K)` it induces the cohomology map
`Hⁿ(Gal(L/K), Lˣ) → Hⁿ(Gal(M'/K'), M'ˣ)`. -/
noncomputable def unitsBaseChangeHom :
    Rep.res ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) :
        Gal(M'/K') →* Gal(L/K))
        (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) ⟶
      Rep.ofMulDistribMulAction Gal(M'/K') M'ˣ :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (Units.map (algebraMap L M' : L →* M')).toAdditive.toIntLinearMap fun σ a =>
      Additive.toMul.injective <| Units.ext <|
        AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L (Rep.toAdditive a).toMul

/-- `unitsBaseChangeHom K L K' M'` is the inclusion `Lˣ → M'ˣ`. -/
theorem unitsBaseChangeHom_apply (a : Lˣ) :
    (unitsBaseChangeHom K L K' M').hom
        ((Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm (Additive.ofMul a)) =
      (Rep.toAdditive (M := Gal(M'/K')) (G := M'ˣ)).symm
        (Additive.ofMul (Units.map (algebraMap L M' : L →* M') a)) :=
  (rfl)

/-- Read through `Rep.toAdditive`, `unitsBaseChangeHom K L K' M'` is
`Units.map (algebraMap L M')`. -/
private theorem toAdditive_comp_unitsBaseChangeHom :
    Rep.toAdditive (M := Gal(M'/K')) (G := M'ˣ) ∘ (unitsBaseChangeHom K L K' M').hom =
      Additive.ofMul ∘ Units.map (algebraMap L M' : L →* M') ∘ Additive.toMul ∘
        Rep.toAdditive (M := Gal(L/K)) (G := Lˣ) := by
  ext x
  obtain ⟨a, rfl⟩ := (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm.surjective x
  rw [← ofMul_toMul a, Function.comp_apply, unitsBaseChangeHom_apply]
  simp

end BaseChange

end

section Composition

variable (K E L M : Type) [Field K] [Field E] [Field L] [Field M] [Algebra K E] [Algebra K L]
  [Algebra K M] [Algebra E M] [Algebra L M] [IsScalarTower K E M] [IsScalarTower K L M]
  [Normal K E] [Normal K M]

/-- Including `Eˣ` into `Mˣ` and then base changing from `M/K` to `M/L` is base change from `E/K`
to `M/L`. -/
private theorem unitsBaseChangeHom_unitsInflationHom
    (x : Rep.res (AlgEquiv.restrictNormalHom E : Gal(M/K) →* Gal(E/K))
      (Rep.ofMulDistribMulAction Gal(E/K) Eˣ)) :
    (unitsBaseChangeHom K M L M).hom ((unitsInflationHom K E M).hom x) =
      (unitsBaseChangeHom K E L M).hom x := by
  apply (Rep.toAdditive (M := Gal(M/L)) (G := Mˣ)).injective
  have h₁ := congrFun (toAdditive_comp_unitsBaseChangeHom K M L M) ((unitsInflationHom K E M).hom x)
  have h₂ := congrFun (toAdditive_comp_unitsInflationHom K E M) x
  have h₃ := congrFun (toAdditive_comp_unitsBaseChangeHom K E L M) x
  simp only [Function.comp_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp

/-- **Inflation followed by restriction is base change.** For `K ⊆ E ⊆ M` and `K ⊆ L ⊆ M`,
inflating a class of `Hⁿ(Gal(E/K), Eˣ)` to `Hⁿ(Gal(M/K), Mˣ)` and restricting it to
`Hⁿ(Gal(M/L), Mˣ)` is the base change map from `E/K` to `M/L`. -/
theorem map_unitsInflationHom_comp_map_unitsBaseChangeHom (n : ℕ) :
    groupCohomology.map (AlgEquiv.restrictNormalHom E) (unitsInflationHom K E M) n ≫
        groupCohomology.map ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K))
          (unitsBaseChangeHom K M L M) n =
      groupCohomology.map ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K E L M) n := by
  rw [← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · rw [AlgEquiv.restrictNormalHom_id, MonoidHom.id_comp]
  · ext x
    simpa using unitsBaseChangeHom_unitsInflationHom K E L M x

end Composition

section InflationRestriction

variable (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- `unitsBaseChangeHom K M L M` is the identity of `Mˣ`, so it is bijective. -/
private theorem unitsBaseChangeHom_self_bijective [Normal K M] :
    Function.Bijective (unitsBaseChangeHom K M L M).hom := by
  refine (Function.Bijective.of_comp_iff' (Rep.toAdditive (M := Gal(M/L)) (G := Mˣ)).bijective
    _).1 ?_
  -- The underlying unit is unchanged, `Units.map (algebraMap M M)` being the identity.
  rw [toAdditive_comp_unitsBaseChangeHom]
  exact Additive.ofMul.bijective.comp <| (Units.map_bijective Function.bijective_id).comp <|
    Additive.toMul.bijective.comp (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)).bijective

variable [Normal K L]

/-- `unitsInflationHom K L M` maps a unit of `L` to its image in `M`. -/
private theorem coe_toMul_unitsInflationHom_apply
    (x : Rep.res (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K))
      (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) :
    ((Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)
        ((unitsInflationHom K L M).hom x)) : Mˣ) : M) =
      algebraMap L M (Additive.toMul (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ) x) : Lˣ) := by
  obtain ⟨a, rfl⟩ := (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm.surjective x
  rw [← ofMul_toMul a, unitsInflationHom_apply]
  simp

/-- `unitsInflationHom K L M` is injective. -/
private theorem unitsInflationHom_injective :
    Function.Injective (unitsInflationHom K L M).hom := by
  refine Function.Injective.of_comp (f := Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)) ?_
  rw [toAdditive_comp_unitsInflationHom]
  exact Additive.ofMul.injective.comp <| (Units.map_injective (algebraMap L M).injective).comp <|
    Additive.toMul.injective.comp (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).injective

variable [FiniteDimensional K M] [IsGalois K M]

/-- The units of `M` fixed by `Gal(M/L)`, the kernel of restriction to `L`, are the units of `L`. -/
private theorem range_unitsInflationHom :
    LinearMap.range (unitsInflationHom K L M).hom.toLinearMap =
      Representation.invariants ((Rep.ofMulDistribMulAction Gal(M/K) Mˣ).ρ.comp
        (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)).ker.subtype) := by
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  ext v
  simp only [LinearMap.mem_range, Representation.mem_invariants,
    Representation.IntertwiningMap.toLinearMap_apply]
  constructor
  · rintro ⟨x, rfl⟩ ⟨s, hs⟩
    refine (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)).injective <| Additive.toMul.injective <|
      Units.ext ?_
    -- `s` acts on a unit of `M` by acting on its underlying element.
    have hρ : ((Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)
        ((Rep.ofMulDistribMulAction Gal(M/K) Mˣ).ρ s ((unitsInflationHom K L M).hom x))) : Mˣ) :
          M) = s (Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)
            ((unitsInflationHom K L M).hom x)) : Mˣ) :=
      rfl
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, hρ, coe_toMul_unitsInflationHom_apply,
      ← AlgEquiv.restrictNormal_commutes,
      ← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M, MonoidHom.mem_ker.1 hs,
      AlgEquiv.one_apply]
  · intro hv
    set u : Mˣ := Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ) v)
    have hfix (τ : Gal(M/L)) : τ (u : M) = u :=
      congrArg (fun w => ((Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ) w) : Mˣ) : M))
        (hv ⟨τ.restrictScalars K,
          AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K L M ▸ ⟨τ, rfl⟩⟩)
    obtain ⟨a, ha⟩ := (mem_range_iff_exists_units_map_eq (algebraMap L M) u).1
      ((IsGalois.mem_range_algebraMap_iff_fixed (F := L) _).2 hfix)
    refine ⟨(Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm (Additive.ofMul a),
      (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)).injective <| Additive.toMul.injective <|
        Units.ext ?_⟩
    rw [coe_toMul_unitsInflationHom_apply, AddEquiv.apply_symm_apply, toMul_ofMul]
    exact congrArg Units.val ha

/-- **The inflation-restriction sequence of relative Brauer groups.** For a tower `K ⊆ L ⊆ M`
with `M/K` finite Galois and `L/K` normal, a class of `H²(Gal(M/K), Mˣ)` is inflated from
`H²(Gal(L/K), Lˣ)` exactly when its restriction to `H²(Gal(M/L), Mˣ)` vanishes. Restriction is the
base change map `unitsBaseChangeHom K M L M` along `Gal(M/L) → Gal(M/K)`. -/
theorem mem_range_map_unitsInflationHom_two_iff
    (x : groupCohomology (Rep.ofMulDistribMulAction Gal(M/K) Mˣ) 2) :
    x ∈ LinearMap.range
        (groupCohomology.map (AlgEquiv.restrictNormalHom L) (unitsInflationHom K L M) 2).hom ↔
      groupCohomology.map ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K M L M) 2 x = 0 := by
  have hι : Function.Injective
      ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K) :
        Gal(M/L) →* Gal(M/K)) := by
    rw [AlgEquiv.restrictNormalHom_id]
    exact AlgEquiv.restrictScalarsHom_injective K
  have hιπ : ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K) :
        Gal(M/L) →* Gal(M/K)).range =
      (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)).ker := by
    rw [AlgEquiv.restrictNormalHom_id, MonoidHom.id_comp]
    exact AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K L M
  have hC : ∀ i < 1, Limits.IsZero
      (groupCohomology (Rep.ofMulDistribMulAction Gal(M/L) Mˣ) (i + 1)) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    have : FiniteDimensional L M := FiniteDimensional.right K L M
    have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    -- `Rep.ofAlgebraAutOnUnits` unfolds to `Rep.ofMulDistribMulAction`, and `H1` to degree one.
    have : Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(M/L) Mˣ) 1) :=
      inferInstanceAs <| Subsingleton <| groupCohomology.H1 (Rep.ofAlgebraAutOnUnits L M)
    exact ModuleCat.isZero_of_subsingleton _
  rw [groupCohomology.range_map_succ_eq_ker_map_succ (AlgEquiv.restrictNormalHom_surjective M)
    (unitsInflationHom_injective K L M) (range_unitsInflationHom K L M) hι hιπ
    (unitsBaseChangeHom_self_bijective K L M) 1 hC]
  rfl

end InflationRestriction

end TauCeti

namespace TauCeti.ClassFieldTheory

/-! Source: `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Basic.lean`. -/

section Splitting

variable (K : Type) [Field K] (E L M : Type) [Field E] [Field L] [Field M] [Algebra K E]
  [Algebra K L] [Algebra K M] [Algebra E M] [Algebra L M] [IsScalarTower K E M]
  [IsScalarTower K L M] [FiniteDimensional K E] [FiniteDimensional K L] [FiniteDimensional K M]
  [Normal K E] [Normal K L] [Normal K M] (ρ : M →ₐ[K] SeparableClosure K)

/-- **A Brauer class is split by `L` exactly when its restriction to `L` vanishes.** Let `E` and
`L` be finite normal extensions of `K` inside a finite normal extension `M` embedded in `Kˢ` by
`ρ`. A class of `Br K` inflated from `y ∈ H²(Gal(E/K), Eˣ)` is inflated from `H²(Gal(L/K), Lˣ)`
exactly when the base change of `y` to `H²(Gal(M/L), Mˣ)` vanishes. -/
theorem relBrInfl_mem_range_relBrInfl_iff
    (y : groupCohomology (Rep.ofMulDistribMulAction Gal(E/K) Eˣ) 2) :
    relBrInfl K E (ρ.comp (IsScalarTower.toAlgHom K E M)) y ∈
        (relBrInfl K L (ρ.comp (IsScalarTower.toAlgHom K L M))).range ↔
      groupCohomology.map ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K E L M) 2 y = 0 := by
  -- `M` is separable over `K`, being embedded in `Kˢ`.
  have : Algebra.IsSeparable K M := Algebra.IsSeparable.of_algHom K (SeparableClosure K) ρ
  have : IsGalois K M := {}
  rw [← map_unitsInflationHom_comp_map_unitsBaseChangeHom, CategoryTheory.comp_apply,
    ← mem_range_map_unitsInflationHom_two_iff, ← relBrInfl_map K E M ρ, AddMonoidHom.mem_range,
    LinearMap.mem_range]
  refine exists_congr fun z => ?_
  rw [← relBrInfl_map K L M ρ]
  exact (relBrInfl_injective K M ρ).eq_iff

end Splitting

end TauCeti.ClassFieldTheory
