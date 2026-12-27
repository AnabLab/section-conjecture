/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BrBaseChange
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.InvariantMap

/-!
# Base change in towers and local splitting

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/BaseChange.lean`.
Includes the composition of decomposition maps from
`TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/Map.lean` and local splitting by the degree from
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/Invariant.lean` at the same revision.
The equivariance of the composite is proved directly. Uses earlier ports without
the module system.
-/

noncomputable section

namespace TauCeti

section

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- **The maps are compatible with composition of extensions** `K → L → M`: if `τ'' : Kˢ → Mˢ`
is the composite of `τ : Kˢ → Lˢ` and `τ' : Lˢ → Mˢ`, the map `G_M → G_K` along `τ''` is the
composite of the maps `G_M → G_L → G_K`. -/
theorem absoluteGaloisGroupMap_absoluteGaloisGroupMap {M : Type*} [Field M] [Algebra K M]
    [Algebra L M] (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)
    (τ'' : SeparableClosure K →ₐ[K] SeparableClosure M) (hτ : ∀ x, τ'' x = τ' (τ x))
    (g : AbsoluteGaloisGroup M) :
    absoluteGaloisGroupMap τ (absoluteGaloisGroupMap τ' g) = absoluteGaloisGroupMap τ'' g := by
  refine ((absoluteGaloisGroupMap_eq_iff τ'').2 fun x ↦ ?_).symm
  rw [hτ, hτ, absoluteGaloisGroupMap_commutes, absoluteGaloisGroupMap_commutes]

section Tower

variable {M : Type*} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)

/-- **The composite embedding `Kˢ → Lˢ → Mˢ`** of separable closures in a tower `K → L → M`:
`τ' : Lˢ →ₐ[L] Mˢ` is in particular `K`-linear, so it composes with `τ : Kˢ →ₐ[K] Lˢ`. -/
def compSeparableClosure : SeparableClosure K →ₐ[K] SeparableClosure M :=
  have : IsScalarTower K L (SeparableClosure M) := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K M (SeparableClosure M),
      IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply L M]
  (τ'.restrictScalars K).comp τ

/-- `compSeparableClosure τ τ'` applies `τ` and then `τ'`. -/
@[simp]
theorem compSeparableClosure_apply (x : SeparableClosure K) :
    compSeparableClosure τ τ' x = τ' (τ x) := by
  rfl

end Tower

end

namespace ClassFieldTheory

open ContCohomology

section

universe u v w

variable (K : Type u) [Field K] (L : Type v) [Field L] [Algebra K L]

/-- **Base change is transitive**: for a tower `K ⊆ L ⊆ M`, base change from `K` to `L` followed
by base change from `L` to `M` is base change from `K` to `M`. -/
@[simp]
theorem brBaseChange_brBaseChange (M : Type w) [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (x : Br K) :
    brBaseChange L M (brBaseChange K L x) = brBaseChange K M x := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let τ' : SeparableClosure L →ₐ[L] SeparableClosure M := IsSepClosed.lift
  let τ'' : SeparableClosure K →ₐ[K] SeparableClosure M := compSeparableClosure τ τ'
  have hpair := explicitMap2_congr_of_eq (AbsoluteGaloisGroup K) (UnitsCoeff K)
    (AbsoluteGaloisGroup M) (UnitsCoeff M) (absoluteGaloisGroupMap τ'')
    ((absoluteGaloisGroupMap τ).comp (absoluteGaloisGroupMap τ')) (unitsCoeffBaseChange τ'')
    ((unitsCoeffBaseChange τ').comp (unitsCoeffBaseChange τ))
    (hf := continuous_of_discreteTopology) (hq := continuous_of_discreteTopology)
    (hφ := unitsCoeffBaseChange_smul τ'')
    (hψ := fun g z ↦
      (congrArg (unitsCoeffBaseChange τ') (unitsCoeffBaseChange_smul τ
        (absoluteGaloisGroupMap τ' g) z)).trans
          (unitsCoeffBaseChange_smul τ' g (unitsCoeffBaseChange τ z)))
    (ContinuousMonoidHom.ext fun g ↦ (absoluteGaloisGroupMap_absoluteGaloisGroupMap τ τ' τ''
      (compSeparableClosure_apply τ τ') g).symm)
    (AddMonoidHom.ext fun _ ↦ Additive.toMul.injective (Units.ext (by simp [τ''])))
  rw [brBaseChange_apply K L τ, brBaseChange_apply L M τ', brBaseChange_apply K M τ'',
    AddEquiv.symm_apply_apply, hpair,
    explicitMap2_comp (G := AbsoluteGaloisGroup K) (M := UnitsCoeff K)
      (H := AbsoluteGaloisGroup L) (N := UnitsCoeff L)
      (K := AbsoluteGaloisGroup M) (P := UnitsCoeff M), AddMonoidHom.comp_apply]

variable {K L} in
/-- **A class split by `L` is split by every extension of `L`.** If the base change of `x` to `L`
vanishes, so does its base change to any field `M` receiving a `K`-embedding of `L`. -/
theorem brBaseChange_eq_zero_of_algHom {M : Type w} [Field M] [Algebra K M] (f : L →ₐ[K] M)
    {x : Br K} (hx : brBaseChange K L x = 0) : brBaseChange K M x = 0 := by
  let : Algebra L M := f.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  rw [← brBaseChange_brBaseChange K L M, hx, map_zero]

end

open _root_.ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]

/-- **A finite extension of degree divisible by `n` splits every `n`-torsion Brauer class** of a
nonarchimedean local field, since base change multiplies the invariant by the degree. -/
theorem brBaseChange_eq_zero_of_dvd_finrank [Algebra.IsSeparable K L] {n : ℕ}
    (hn : n ∣ Module.finrank K L) (x : Br K) (hx : n • x = 0) : brBaseChange K L x = 0 := by
  obtain ⟨m, hm⟩ := hn
  apply (invMap L).injective
  rw [map_zero, brBaseChange_eq_brRes K L IsSepClosed.lift, invMap_brRes, hm, mul_nsmul,
    ← map_nsmul, hx, map_zero, nsmul_zero]

end ClassFieldTheory

end TauCeti
