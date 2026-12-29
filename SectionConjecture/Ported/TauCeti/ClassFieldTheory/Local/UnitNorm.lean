/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.Reciprocity
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Basic
import TauCeti.NumberTheory.LocalField.InertiaDegree

/-!
# A local abelian extension in which all units are norms is unramified

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/NumberTheory/ClassFieldTheory/Local/Conductor/Basic.lean`.
Use the proof of the conductor-zero criterion directly with the norm subgroup,
omitting the conductor and its existence proof. Includes the valuation lemma from
`TauCeti/NumberTheory/LocalField/Norm/Basic.lean` at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`. Uses an earlier port without the module system.
-/

noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- If the units of `K` are norms from `L`, then the norm group contains every element of `Kˣ`
whose valuation is divisible by the residue degree `f(L/K)`: such an element is a power of the
norm of a uniformizer of `L` times a unit. -/
theorem comap_zmultiples_inertiaDegree_le_normGroup
    (hU : unitFiltration K 0 ≤ normGroup K L) :
    (AddSubgroup.zmultiples (inertiaDegree K L : ℤ)).toSubgroup.comap (normalizedValuation K) ≤
      normGroup K L := by
  intro x hx
  obtain ⟨k, hk⟩ : (inertiaDegree K L : ℤ) ∣ (normalizedValuation K x).toAdd :=
    Int.mem_zmultiples_iff.mp ((Multiplicative.mem_toSubgroup _ _).mp hx)
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := L) (Multiplicative.ofAdd 1)
  let y := Algebra.normUnits K ϖ
  have hy : y ∈ normGroup K L := mem_normGroup_iff.2 ⟨ϖ, by simp [y]⟩
  -- `x * y ^ (-k)` has valuation zero, so it is a unit and hence a norm.
  have hunit : x * y ^ (-k) ∈ normGroup K L := by
    refine hU <| (mem_unitFiltration_zero _).2 <| (normalizedValuation_eq_one_iff _).1 ?_
    apply Multiplicative.toAdd.injective
    simp only [y, map_mul, map_zpow, toAdd_mul, toAdd_zpow, toAdd_normalizedValuation_norm, hϖ,
      toAdd_ofAdd, hk, toAdd_one, smul_eq_mul]
    ring
  simpa using mul_mem hunit (zpow_mem hy k)

end TauCeti

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [IsGalois K L] [IsMulCommutative Gal(L/K)]

/-- A finite abelian extension of local fields in which every unit is a norm is unramified. -/
theorem isUnramified_of_unitFiltration_zero_le_normGroup
    (hU : unitFiltration K 0 ≤ normGroup K L) : IsUnramified K L := by
  have hf := inertiaDegree_pos (K := K) (L := L)
  have hdvd := Subgroup.index_dvd_of_le (comap_zmultiples_inertiaDegree_le_normGroup hU)
  rw [Subgroup.index_comap_of_surjective _ normalizedValuation_surjective,
    AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast,
    index_normGroup_of_isMulCommutative, ← ramificationIndex_mul_inertiaDegree K L] at hdvd
  rw [isUnramified_iff_ramificationIndex_eq_one]
  exact Nat.dvd_one.mp <| (Nat.mul_dvd_mul_iff_right hf).mp (by rwa [one_mul])

end TauCeti.ClassFieldTheory
