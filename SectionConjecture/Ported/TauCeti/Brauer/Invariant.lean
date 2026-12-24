/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Brauer.BaseChange
import SectionConjecture.Ported.TauCeti.Brauer.LocalH2Bound
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.LocalField.FiniteExtension.Tower

/-!
# Splitting the local Brauer group by unramified extensions

Ported from `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Invariant.lean`
at TauCeti revision `60d20a3f9e61779462285003ca03dae654693043`. The argument for the compositum uses
the reverse implication from `TauCeti/FieldTheory/IntermediateField/Adjoin/EqTop.lean`
at the same revision. The pinned library supplies the compatible valuation and topology
using its finite-extension constructions.
-/

noncomputable section

open IntermediateField

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The unramified extension of degree `f` of `K` inside its separable closure. -/
local notation "𝓤" f:max => unramifiedExtension K (SeparableClosure K) f

/-- The restriction criterion applied to an unramified extension and its compositum. -/
private theorem range_relBrInfl_le_of_unramified
    (L E M : Type) [Field L] [Field E] [Field M] [Algebra K L] [Algebra K E] [Algebra K M]
    [Algebra L M] [Algebra E M] [IsScalarTower K L M] [IsScalarTower K E M]
    [FiniteDimensional K L] [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K L] [Normal K E] [IsGalois K M]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension K L] [IsUnramified K L] (ρ : M →ₐ[K] SeparableClosure K)
    (hadj : adjoin E (Set.range (IsScalarTower.toAlgHom K L M)) = ⊤)
    (hdeg : Module.finrank K L = Module.finrank K E) :
    (relBrInfl K L (ρ.comp (IsScalarTower.toAlgHom K L M))).range ≤
      (relBrInfl K E (ρ.comp (IsScalarTower.toAlgHom K E M))).range := by
  rintro _ ⟨y, rfl⟩
  refine (relBrInfl_mem_range_relBrInfl_iff K L E M ρ y).2 ?_
  have : FiniteDimensional E M := FiniteDimensional.right K E M
  have : IsGalois E M := IsGalois.tower_top_of_isGalois K E M
  let _ := finiteExtensionValuativeRel K E
  let _ := finiteExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := finiteExtension_valuativeExtension K E
  let _ := finiteExtensionValuativeRel K M
  let _ := finiteExtensionNormedFieldTopology K M
  have := finiteExtension_isNonarchimedeanLocalField K M
  have : ValuativeExtension L M := finiteExtension_valuativeExtension_tower K L M
  have : ValuativeExtension E M := finiteExtension_valuativeExtension_tower K E M
  have : IsUnramified E M := IsUnramified.of_adjoin_range_eq_top (K := K) (L := L) _ hadj
  exact map_baseChange_eq_zero_of_finrank_dvd K L E M (dvd_of_eq hdeg) y

/-- An unramified layer of the same degree as a finite Galois extension has
all of its relative Brauer classes split by that extension. -/
private theorem range_relBrInfl_le_of_same_degree
    (L E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K E] [Normal K E]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension K L] [IsUnramified K L] (hdeg : Module.finrank K L = Module.finrank K E) :
    (relBrInfl K L L.val).range ≤ (relBrInfl K E E.val).range := by
  -- The compositum `M = E L`, as an extension of `L` and of `E`.
  let M := E ⊔ L
  let _ : Algebra L M := (inclusion le_sup_right).toAlgebra
  let _ : Algebra E M := (inclusion le_sup_left).toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K E M := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsSeparable K M := Algebra.IsSeparable.of_algHom K _ M.val
  have : IsGalois K M := {}
  -- `M` is generated over `E` by `L`. The images of `E` and `L` in `M` are the intermediate
  -- fields `restrict le_sup_left` and `restrict le_sup_right`, by definition of the algebra
  -- structures, and they lift to `E` and `L` in `Kˢ`.
  have hadj : adjoin E (Set.range (IsScalarTower.toAlgHom K L M)) = ⊤ := by
    have hsup : (IsScalarTower.toAlgHom K E M).fieldRange ⊔
        (IsScalarTower.toAlgHom K L M).fieldRange = ⊤ := by
      apply lift_injective M
      rw [lift_sup, lift_top]
      exact congrArg₂ (· ⊔ ·) (lift_restrict le_sup_left) (lift_restrict le_sup_right)
    refine restrictScalars_eq_top_iff.mp (top_le_iff.mp (hsup ▸ sup_le ?_ ?_))
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.algebraMap_mem _ x
    · rintro _ ⟨x, rfl⟩
      exact subset_adjoin E _ ⟨x, rfl⟩
  have hl : M.val.comp (IsScalarTower.toAlgHom K L M) = L.val := by ext; rfl
  have he : M.val.comp (IsScalarTower.toAlgHom K E M) = E.val := by ext; rfl
  have hr := range_relBrInfl_le_of_unramified K L E M M.val hadj hdeg
  rwa [hl, he] at hr

/-- **A Brauer class is split by a finite Galois extension of degree `n` exactly when it is split
by the unramified extension of degree `n`.** For `E/K` finite normal inside `Kˢ`, the classes of
`Br K` inflated from `H²(Gal(E/K), Eˣ)` are those inflated from `H²(Gal(Kₙ/K), Kₙˣ)`, where `Kₙ` is
the unramified extension of degree `n = [E : K]` inside `Kˢ`. -/
theorem range_relBrInfl_eq_range_relBrInfl_unramifiedExtension
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [Normal K E] :
    (relBrInfl K E E.val).range =
      (relBrInfl K (𝓤 (Module.finrank K E)) (𝓤 _).val).range := by
  set n := Module.finrank K E
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  let _ := finiteExtensionValuativeRel K (𝓤 n)
  let _ := finiteExtensionNormedFieldTopology K (𝓤 n)
  have := finiteExtension_isNonarchimedeanLocalField K (𝓤 n)
  have := finiteExtension_valuativeExtension K (𝓤 n)
  have : IsUnramified K (𝓤 n) := isUnramified_unramifiedExtension hn
  let _ := finiteExtensionValuativeRel K E
  let _ := finiteExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := finiteExtension_valuativeExtension K E
  have : Algebra.IsSeparable K E := Algebra.IsSeparable.of_algHom K _ E.val
  have : IsGalois K E := {}
  -- The two groups have orders dividing `n` and equal to `n`.
  have hE : Nat.card (relBrInfl K E E.val).range ∣ n := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective (relBrInfl_injective K E E.val)).toEquiv]
    exact TauCeti.natCard_H2_units_dvd_finrank K E
  have hU : Nat.card (relBrInfl K (𝓤 n) (𝓤 n).val).range = n := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective (relBrInfl_injective K _ _)).toEquiv,
      natCard_H2_unramified, finrank_unramifiedExtension hn]
  have : Finite (relBrInfl K E E.val).range :=
    Nat.finite_of_card_ne_zero fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hE))
  exact (AddSubgroup.eq_of_le_of_card_ge
    (range_relBrInfl_le_of_same_degree K (𝓤 n) E (finrank_unramifiedExtension hn))
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hE).trans hU.ge)).symm

/-- **Every Brauer class of a nonarchimedean local field is split by an unramified extension.** -/
@[simp]
theorem unramifiedBr_eq_top : unramifiedBr K = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨E, _, _, y, rfl⟩ := exists_relBrInfl_eq x
  obtain ⟨z, hz⟩ : relBrInfl K E E.val y ∈ (relBrInfl K (𝓤 (Module.finrank K E)) (𝓤 _).val).range :=
    range_relBrInfl_eq_range_relBrInfl_unramifiedExtension K E ▸ ⟨y, rfl⟩
  exact (mem_unramifiedBr_iff K).2 ⟨⟨Module.finrank K E, Module.finrank_pos⟩, z, hz⟩

end TauCeti.ClassFieldTheory
