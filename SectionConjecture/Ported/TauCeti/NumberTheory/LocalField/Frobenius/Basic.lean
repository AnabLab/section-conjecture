/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti, commit 60d20a3f9e61779462285003ca03dae654693043,
file `TauCeti/NumberTheory/LocalField/Frobenius/Basic.lean`.
-/
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.Frobenius

/-!
# Arithmetic Frobenius under base change

The section `BaseChange` of the current Tau Ceti file: for finite unramified extensions `L/K` and
`L'/K'` with `K ⊆ K'` and `L ⊆ L'`, the arithmetic Frobenius of `L'/K'` restricts on `L` to the
`f(K'/K)`-th power of that of `L/K`
(`TauCeti.frobeniusAlgEquiv_restrictScalars_restrictNormal`).
-/

open ValuativeRel

namespace TauCeti

section BaseChange

variable {K L K' L' : Type*}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
  [Algebra K K'] [ValuativeExtension K K']
  [Algebra K' L'] [ValuativeExtension K' L'] [FiniteDimensional K' L'] [IsGalois K' L']
  [Algebra K L'] [IsScalarTower K K' L'] [Algebra L L'] [IsScalarTower K L L']
  [ValuativeExtension L L']

/-- **Arithmetic Frobenius under base change.** Let `L/K` and `L'/K'` be finite unramified
extensions with `K ⊆ K'` and `L ⊆ L'`. The arithmetic Frobenius of `L'/K'`, restricted to `L`, is
the power of the arithmetic Frobenius of `L/K` by the residue degree `f(K'/K)`. -/
@[simp]
theorem frobeniusAlgEquiv_restrictScalars_restrictNormal [IsUnramified K L] [IsUnramified K' L'] :
    ((frobeniusAlgEquiv (K := K') (L := L')).restrictScalars K).restrictNormal L =
      frobeniusAlgEquiv (K := K) (L := L) ^ inertiaDegree K K' := by
  let σ := ((frobeniusAlgEquiv (K := K') (L := L')).restrictScalars K).restrictNormal L
  let : Fintype 𝓀[K] := Fintype.ofFinite _
  apply (residueFieldAutEquiv (K := K) (L := L)).injective
  ext x
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  have hφ : residueFieldAutEquiv (frobeniusAlgEquiv (K := K) (L := L)) =
      FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[K] 𝓀[L] := by
    rw [residueFieldAutEquiv_apply, MulSemiringAction.toAlgAut_apply,
      residueField_toAlgEquiv_frobeniusAlgEquiv]
  rw [map_pow, hφ, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Fintype.card_eq_nat_card, ← natCard_residueField K K', residueFieldAutEquiv_apply,
    MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply,
    ← IsLocalRing.ResidueField.residue_smul]
  -- The iterate of the finite-field Frobenius is the `fun x ↦ x ^ q` of Mathlib, applied.
  beta_reduce
  rw [← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  -- The congruence of the Frobenius of `L'/K'` at `y ∈ 𝒪[L]` descends from `𝒪[L']` to `𝒪[L]`.
  have hσ := valuation_frobeniusAlgEquiv_sub_pow (K := K') (L := L') (algebraMap 𝒪[L] 𝒪[L'] y)
  have hd : algebraMap 𝒪[L] 𝒪[L'] (σ • y - y ^ Nat.card 𝓀[K']) ∈ 𝓂[L'] := by
    refine (Valuation.mem_maximalIdeal_iff (v := valuation L')).2 ?_
    rwa [Valuation.HasExtension.val_algebraMap, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow,
      AlgEquiv.coe_smul_integerRing, map_sub, map_pow, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictScalars_apply,
      ← Valuation.HasExtension.val_algebraMap (vA := valuation L')]
  exact (Valuation.HasExtension.algebraMap_mem_maximalIdeal_iff (valuation L) (valuation L')).mp hd

end BaseChange

end TauCeti
