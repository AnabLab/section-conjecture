/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti, commit 60d20a3f9e61779462285003ca03dae654693043,
file `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Unramified.lean`.
-/
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified
import SectionConjecture.Ported.TauCeti.FieldTheory.GaloisCohomology.Cyclic
import SectionConjecture.Ported.TauCeti.FieldTheory.GaloisCohomology.Inflation
import SectionConjecture.Ported.TauCeti.NumberTheory.LocalField.Frobenius.Basic

/-!
# The unramified invariant under change of ground field

The section `BaseChange` of the current Tau Ceti file. For an extension `K'/K` of nonarchimedean
local fields and unramified layers `L/K` and `L'/K'` with `L ⊆ L'`, the map
`H²(Gal(L/K), Lˣ) → H²(Gal(L'/K'), L'ˣ)` induced by restriction multiplies the local invariant by
`[K' : K]` (`TauCeti.ClassFieldTheory.unramifiedInv_map_baseChange`), so it is zero when `[L : K]`
divides `[K' : K]` (`TauCeti.ClassFieldTheory.map_baseChange_eq_zero_of_finrank_dvd`).

The pinned Tau Ceti proves that arithmetic Frobenius generates `Gal(L/K)` in a private lemma; it
is restated here as `TauCeti.ClassFieldTheory.mem_zpowers_frobeniusAlgEquiv'`.
-/

noncomputable section

open ValuativeRel groupCohomology

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

section Invariant

variable [FiniteDimensional K L] [IsGalois K L] [IsUnramified K L]

/-- Arithmetic Frobenius generates the Galois group of an unramified layer. -/
theorem mem_zpowers_frobeniusAlgEquiv' (σ : L ≃ₐ[K] L) :
    σ ∈ Subgroup.zpowers (frobeniusAlgEquiv (K := K) (L := L)) := by
  rw [zpowers_frobeniusAlgEquiv]
  exact Subgroup.mem_top σ

/-- The unramified class is the cyclic class at arithmetic Frobenius. -/
theorem unramifiedClass_eq_cyclicClass' :
    unramifiedClass K L = cyclicClass (mem_zpowers_frobeniusAlgEquiv' K L) :=
  rfl

section BaseChange

variable (K' : Type) [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [Algebra K K'] [ValuativeExtension K K']

variable (L' : Type) [Field L'] [ValuativeRel L'] [TopologicalSpace L']
  [IsNonarchimedeanLocalField L'] [Algebra K' L'] [ValuativeExtension K' L']
  [FiniteDimensional K' L'] [IsGalois K' L'] [IsUnramified K' L']
  [Algebra K L'] [IsScalarTower K K' L'] [Algebra L L'] [IsScalarTower K L L']
  [ValuativeExtension L L']

/-- **Base change of unramified classes.** Let `K'/K` be an extension of nonarchimedean local
fields, of residue degree `f(K'/K)`, and let `L'/K'` be an unramified layer containing `L`. Then
the map `H²(Gal(L/K), Lˣ) → H²(Gal(L'/K'), L'ˣ)` induced by restriction `Gal(L'/K') → Gal(L/K)`
sends the class of `a ∈ Kˣ` to the class of `a ^ (f(K'/K) · [L' : K'] / [L : K])`. -/
@[simp]
theorem map_unramifiedClass_baseChange (a : Kˣ) :
    groupCohomology.map ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K L K' L') 2 (unramifiedClass K L (Additive.ofMul a)) =
      unramifiedClass K' L' (Additive.ofMul (Units.map (algebraMap K K' : K →* K') a ^
        (inertiaDegree K K' * Module.finrank K' L' / Module.finrank K L))) :=
  -- Arithmetic Frobenius of `L'/K'` restricts to the `f(K'/K)`-th power of that of `L/K`.
  by
    rw [unramifiedClass_eq_cyclicClass', unramifiedClass_eq_cyclicClass']
    exact map_cyclicClass_baseChange (mem_zpowers_frobeniusAlgEquiv' K L)
      (mem_zpowers_frobeniusAlgEquiv' K' L') _ frobeniusAlgEquiv_restrictScalars_restrictNormal a

/-- **The unramified invariant under base change.** Let `K'/K` be an extension of nonarchimedean
local fields and let `L'/K'` be an unramified layer containing `L`. Then the map
`H²(Gal(L/K), Lˣ) → H²(Gal(L'/K'), L'ˣ)` induced by restriction `Gal(L'/K') → Gal(L/K)` multiplies
the local invariant by `[K' : K]`. -/
@[simp]
theorem unramifiedInv_map_baseChange (x : H2 (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ)) :
    unramifiedInv K' L'
        (groupCohomology.map ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
          (unitsBaseChangeHom K L K' L') 2 x) =
      Module.finrank K K' • unramifiedInv K L x := by
  obtain ⟨a, rfl⟩ := unramifiedClass_surjective K L x
  obtain ⟨a, rfl⟩ : ∃ b : Kˣ, Additive.ofMul b = a := ⟨a.toMul, rfl⟩
  have : ValuativeExtension K L' := ValuativeExtension.trans K L L'
  -- `f(K'/K) · [L' : K'] = f(L'/K) = f(L/K) · f(L'/L) = [L : K] · f(L'/L)`.
  have hm :
      inertiaDegree K K' * Module.finrank K' L' = Module.finrank K L * inertiaDegree L L' := by
    rw [← IsUnramified.inertiaDegree_eq_finrank, ← IsUnramified.inertiaDegree_eq_finrank,
      ← inertiaDegree_tower, ← inertiaDegree_tower]
  rw [map_unramifiedClass_baseChange K L K' L', unramifiedInv_unramifiedClass,
    unramifiedInv_unramifiedClass, map_pow, toAdd_pow, toAdd_normalizedValuation_algebraMap, hm,
    Nat.mul_div_cancel_left _ Module.finrank_pos, ← AddCircle.coe_nsmul,
    ← ramificationIndex_mul_inertiaDegree K K']
  congr 1
  have hm' : (inertiaDegree K K' * Module.finrank K' L' : ℚ) =
      Module.finrank K L * inertiaDegree L L' := by exact_mod_cast hm
  have hL : (Module.finrank K L : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hL' : (Module.finrank K' L' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  linear_combination (-(ramificationIndex K K' * (normalizedValuation K a).toAdd) : ℚ) * hm'

/-- **Unramified classes split by a ground field of multiple degree.** Let `K'/K` be an extension
of nonarchimedean local fields whose degree is a multiple of `[L : K]`, and let `L'/K'` be an
unramified layer containing `L`. Then the map `H²(Gal(L/K), Lˣ) → H²(Gal(L'/K'), L'ˣ)` induced by
restriction `Gal(L'/K') → Gal(L/K)` is zero. -/
theorem map_baseChange_eq_zero_of_finrank_dvd (h : Module.finrank K L ∣ Module.finrank K K')
    (x : H2 (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ)) :
    groupCohomology.map ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
      (unitsBaseChangeHom K L K' L') 2 x = 0 := by
  refine (injective_iff_map_eq_zero _).1 (unramifiedInv_injective K' L') _ ?_
  -- The invariant of `x` has order dividing `[L : K]`, hence `[K' : K]`.
  obtain ⟨d, hd⟩ := h
  have hx : Module.finrank K L • unramifiedInv K L x = 0 := by
    rw [← AddSubgroup.torsionBy.nsmul_iff, ← SetLike.mem_coe, ← range_unramifiedInv]
    exact Set.mem_range_self x
  rw [unramifiedInv_map_baseChange, hd, mul_nsmul, hx, nsmul_zero]

end BaseChange

end Invariant

end TauCeti.ClassFieldTheory
