/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti, commit 60d20a3f9e61779462285003ca03dae654693043,
file `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Invariant.lean`.
-/
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified
import TauCeti.NumberTheory.LocalField.FiniteExtension.Tower
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import SectionConjecture.Ported.TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import SectionConjecture.Ported.TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import SectionConjecture.Ported.TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import SectionConjecture.Ported.TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified

/-!
# Every Brauer class of a local field is split by an unramified extension

The first part of the current Tau Ceti file: for a nonarchimedean local field `K`, the unramified
Brauer group is all of `Br K` (`TauCeti.ClassFieldTheory.unramifiedBr_eq_top`). A class split by a
finite Galois extension `E/K` of degree `n` is split by the unramified extension `Kₙ` of degree
`n`, because the base change of `Kₙ/K` to `E` kills `H²(Gal(Kₙ/K), Kₙˣ)`; comparing orders, the
two groups of split classes are equal
(`TauCeti.ClassFieldTheory.range_relBrInfl_eq_range_relBrInfl_unramifiedExtension`).

## References

* J.-P. Serre, *Local Fields*, Chapter XIII, §3.
* J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter VI (Serre, *Local
  Class Field Theory*), §1.
-/

noncomputable section

open IntermediateField

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The unramified extension of degree `f` of `K` inside its separable closure. -/
local notation "𝓤" f:max => unramifiedExtension K (SeparableClosure K) f

-- Adapted: on the pinned Mathlib this proof takes about 244000 heartbeats, mostly to set up the
-- canonical local field structures on the three fields.
set_option maxHeartbeats 400000 in
/-- **The classes split by the unramified extension of degree `[E : K]` are split by `E`.** -/
private theorem range_relBrInfl_unramifiedExtension_le
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [Normal K E] {n : ℕ}
    (hEn : Module.finrank K E = n) :
    (relBrInfl K (𝓤 n) (𝓤 n).val).range ≤ (relBrInfl K E E.val).range := by
  have hn : n ≠ 0 := hEn ▸ Module.finrank_pos.ne'
  -- The compositum `M = E Kₙ`, as an extension of `Kₙ` and of `E`.
  let M := E ⊔ 𝓤 n
  let _ : Algebra (𝓤 n) M := (inclusion le_sup_right).toAlgebra
  let _ : Algebra E M := (inclusion le_sup_left).toAlgebra
  have : IsScalarTower K (𝓤 n) M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K E M := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional E M := FiniteDimensional.right K E M
  have : Algebra.IsSeparable K M := Algebra.IsSeparable.of_algHom K _ M.val
  have : IsGalois K M := {}
  have : IsGalois E M := IsGalois.tower_top_of_isGalois K E M
  -- `M` is generated over `E` by `Kₙ`. The images of `E` and `Kₙ` in `M` are the intermediate
  -- fields `restrict le_sup_left` and `restrict le_sup_right`, by definition of the algebra
  -- structures, and they lift to `E` and `Kₙ` in `Kˢ`.
  have hadj : adjoin E (Set.range (IsScalarTower.toAlgHom K (𝓤 n) M)) = ⊤ := by
    refine (AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top _).2
      (lift_injective M ?_)
    rw [lift_sup, lift_top]
    exact congrArg₂ (· ⊔ ·) (lift_restrict le_sup_left) (lift_restrict le_sup_right)
  -- A class inflated from `Kₙ` is split by `E` when its base change to `M/E` vanishes.
  rintro _ ⟨y, rfl⟩
  -- `M.val` restricts to the inclusions `(𝓤 n).val` and `E.val`, by definition of the algebra
  -- structures, so the splitting criterion applies to the inflations along these inclusions.
  -- (Adapted: the pinned Mathlib times out checking these equalities by unification, so they are
  -- rewritten explicitly.)
  have key := relBrInfl_mem_range_relBrInfl_iff K (𝓤 n) E M M.val y
  have h₁ : M.val.comp (IsScalarTower.toAlgHom K (𝓤 n) M) = (𝓤 n).val := AlgHom.ext fun _ => rfl
  have h₂ : M.val.comp (IsScalarTower.toAlgHom K E M) = E.val := AlgHom.ext fun _ => rfl
  rw [h₁, h₂] at key
  refine key.2 ?_
  -- The canonical structures of nonarchimedean local field on `Kₙ`, `E` and `M`.
  let _ := finiteExtensionValuativeRel K (𝓤 n)
  let _ := finiteExtensionNormedFieldTopology K (𝓤 n)
  have := finiteExtension_isNonarchimedeanLocalField K (𝓤 n)
  have := finiteExtension_valuativeExtension K (𝓤 n)
  have : IsUnramified K (𝓤 n) := isUnramified_unramifiedExtension hn
  let _ := finiteExtensionValuativeRel K E
  let _ := finiteExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := finiteExtension_valuativeExtension K E
  let _ := finiteExtensionValuativeRel K M
  let _ := finiteExtensionNormedFieldTopology K M
  have := finiteExtension_isNonarchimedeanLocalField K M
  have : ValuativeExtension (𝓤 n) M := finiteExtension_valuativeExtension_tower K (𝓤 n) M
  have : ValuativeExtension E M := finiteExtension_valuativeExtension_tower K E M
  -- `M/E` is unramified, being generated over `E` by the unramified extension `Kₙ`, and
  -- `[Kₙ : K] = [E : K]`.
  have : IsUnramified E M := IsUnramified.of_adjoin_range_eq_top (K := K) (L := 𝓤 n) _ hadj
  exact map_baseChange_eq_zero_of_finrank_dvd K (𝓤 n) E M
    (by rw [finrank_unramifiedExtension hn, hEn]) y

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
  exact (AddSubgroup.eq_of_le_of_card_ge (range_relBrInfl_unramifiedExtension_le K E rfl)
    (hU ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hE)).symm

/-- **Every Brauer class of a nonarchimedean local field is split by an unramified extension.** -/
@[simp]
theorem unramifiedBr_eq_top : unramifiedBr K = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨E, _, _, y, rfl⟩ := exists_relBrInfl_eq x
  obtain ⟨z, hz⟩ : relBrInfl K E E.val y ∈ (relBrInfl K (𝓤 (Module.finrank K E)) (𝓤 _).val).range :=
    range_relBrInfl_eq_range_relBrInfl_unramifiedExtension K E ▸ ⟨y, rfl⟩
  #adaptation_note /-- Between Mathlib 31ce06ea and 9a422c5b (upstream PR not yet identified),
  leaving the degree as `_` in the anonymous `ℕ+` made unification time out, so the degree is now
  given explicitly. The original proof:
  ```
  exact (mem_unramifiedBr_iff K).2 ⟨⟨_, Module.finrank_pos⟩, z, hz⟩
  ```
  -/
  exact (mem_unramifiedBr_iff K).2 ⟨⟨Module.finrank K E, Module.finrank_pos⟩, z, hz⟩

end TauCeti.ClassFieldTheory
