/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti, commit 60d20a3f9e61779462285003ca03dae654693043,
file `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Basic.lean`.
-/
import SectionConjecture.Ported.TauCeti.FieldTheory.GaloisCohomology.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic

/-!
# Splitting of Brauer classes

The section `Splitting` of the current Tau Ceti file, which the pinned version lacks: a class of
`Br K` inflated from `H²(Gal(E/K), Eˣ)` is inflated from `H²(Gal(L/K), Lˣ)` exactly when its base
change to `H²(Gal(M/L), Mˣ)` vanishes
(`TauCeti.ClassFieldTheory.relBrInfl_mem_range_relBrInfl_iff`).
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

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
