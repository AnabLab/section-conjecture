/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Brauer.Invariant
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified
import SectionConjecture.Ported.TauCeti.NumberTheory.ClassFieldTheory.Brauer.Restriction
import SectionConjecture.Ported.TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import TauCeti.NumberTheory.LocalField.FiniteExtension.Tower
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange

/-!
# The local invariant of the Brauer group

Ported from `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Invariant.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`, from `invMap` on. The splitting results before it
(`unramifiedBr_eq_top`) are in `SectionConjecture/Ported/TauCeti/Brauer/Invariant.lean`, and
`range_invMap_comp_relBrInfl` and the two `brBaseChange_eq_zero` results are left out.

Let `K` be a nonarchimedean local field with separable closure `Kˢ`. This file proves that every
class of the Brauer group `Br K = H²(G_K, (Kˢ)ˣ)` is split by an unramified extension of `K`, and
constructs the **local invariant**

`inv_K : Br K ≃+ ℚ/ℤ`,

normalized by arithmetic Frobenius: on a class inflated from an unramified layer `E/K` inside
`Kˢ` it is the invariant `TauCeti.ClassFieldTheory.unramifiedInv K E` of the layer.

Let `E/K` be a finite Galois extension inside `Kˢ` of degree `n`, and let `Kₙ` be the unramified
extension of degree `n` inside `Kˢ`. The classes of `Br K` split by `E` and by `Kₙ` are the same.
Indeed, let `x ∈ H²(Gal(Kₙ/K), Kₙˣ)` and let `M = E Kₙ`. The extension `M/E` is unramified, and
the restriction of `x` to `H²(Gal(M/E), Mˣ)` has invariant `[E : K] · inv_K(x) = n · inv_K(x)`
(`TauCeti.ClassFieldTheory.unramifiedInv_map_baseChange`), which vanishes since `inv_K(x)` has
order dividing `n`. So the inflation of `x` to `Br K` is split by `E`
(`TauCeti.ClassFieldTheory.relBrInfl_mem_range_relBrInfl_iff`). The classes split by `Kₙ` thus
form a subgroup of order `n` (`TauCeti.ClassFieldTheory.natCard_H2_unramified`) of the classes
split by `E`, which have order dividing `n` (`TauCeti.natCard_H2_units_dvd_finrank`), so the two
groups agree. Since every Brauer class is split by some finite Galois extension
(`TauCeti.ClassFieldTheory.exists_relBrInfl_eq`), the unramified Brauer group
`TauCeti.ClassFieldTheory.unramifiedBr K` is all of `Br K`, and its invariant
`TauCeti.ClassFieldTheory.unramifiedBrInv K` is defined on the whole Brauer group.

Let `L/K` be a finite extension of nonarchimedean local fields, embedded in `Kˢ`. Restriction
`TauCeti.ClassFieldTheory.brRes K L σ` multiplies the invariant by `[L : K]`. Indeed, a class
inflated from the unramified extension `K_f/K` of degree `f` restricts to the class inflated
along the base change `H²(Gal(K_f/K), K_fˣ) → H²(Gal(L_f/L), L_fˣ)`, where `L_f/L` is the
unramified extension of degree `f`, which contains the image of `K_f` under the identification
`Kˢ ≃ Lˢ` (`TauCeti.unramifiedExtension_le_restrictScalars_unramifiedExtension`,
`TauCeti.ClassFieldTheory.brBaseChange_eq_brRes`,
`TauCeti.ClassFieldTheory.brBaseChange_relBrInfl`), and this base change multiplies the unramified
invariant by `[L : K]` (`TauCeti.ClassFieldTheory.unramifiedInv_map_baseChange`). Since
multiplication by `[L : K]` is surjective on `ℚ/ℤ`, restriction is surjective, and corestriction
`TauCeti.ClassFieldTheory.brCor K L σ` preserves the invariant because
`brCor ∘ brRes = [L : K]` (`TauCeti.ClassFieldTheory.brCor_brRes`).

## Main definitions

* `TauCeti.ClassFieldTheory.invMap K`: the local invariant `Br K ≃+ ℚ/ℤ`.

## Main results

* `TauCeti.ClassFieldTheory.range_relBrInfl_eq_range_relBrInfl_unramifiedExtension`: a Brauer
  class is split by a finite Galois extension of degree `n` exactly when it is split by the
  unramified extension of degree `n`.
* `TauCeti.ClassFieldTheory.unramifiedBr_eq_top`: every Brauer class is split by an unramified
  extension.
* `TauCeti.ClassFieldTheory.invMap_eq_unramifiedBrInv`: the local invariant is the invariant of
  the unramified Brauer group.
* `TauCeti.ClassFieldTheory.invMap_relBrInfl`: on a class inflated from an unramified layer, the
  invariant is the invariant `unramifiedInv` of the layer.
* `TauCeti.ClassFieldTheory.invMap_relBrInfl_unramified`: the same, for an unramified extension
  embedded in `Kˢ` by an arbitrary embedding.
* `TauCeti.ClassFieldTheory.range_invMap_comp_relBrInfl`: the invariants of the classes split by a
  finite normal extension `L/K` embedded in `Kˢ` by `σ` are the elements of `ℚ/ℤ` killed by
  `[L : K]`.
* `TauCeti.ClassFieldTheory.invMap_brRes`: the restriction square
  `inv_L (brRes x) = [L : K] • inv_K x`.
* `TauCeti.ClassFieldTheory.brRes_surjective`: restriction of Brauer classes is surjective.
* `TauCeti.ClassFieldTheory.invMap_brCor`: the corestriction square `inv_K (brCor y) = inv_L y`.
* `TauCeti.ClassFieldTheory.brCor_bijective`: corestriction of Brauer classes is bijective.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_of_dvd_finrank`: a finite extension of degree
  divisible by `n` splits every `n`-torsion Brauer class.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_of_isPrimitiveRoot`: a root of unity of
  order `q^n - 1` splits every `n`-torsion Brauer class of a nonarchimedean local field.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, Proposition 7.2 and Lemma 7.3.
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

/-- **The local invariant** `inv_K : Br K ≃+ ℚ/ℤ` of a nonarchimedean local field `K`, normalized
by arithmetic Frobenius: on the classes inflated from an unramified extension `E/K` inside `Kˢ`
it is the invariant `TauCeti.ClassFieldTheory.unramifiedInv K E` of the layer
(`invMap_relBrInfl`). -/
def invMap : Br K ≃+ AddCircle (1 : ℚ) :=
  (AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr (unramifiedBr_eq_top K).symm)).trans
    (unramifiedBrInv K)

/-- The local invariant of a Brauer class is its invariant in the unramified Brauer group. -/
theorem invMap_eq_unramifiedBrInv (x : Br K) (hx : x ∈ unramifiedBr K) :
    invMap K x = unramifiedBrInv K ⟨x, hx⟩ := by
  rw [invMap, AddEquiv.trans_apply, AddEquiv.trans_apply]
  exact congrArg _ (Subtype.ext (by
    rw [AddEquiv.addSubgroupCongr_apply, AddSubgroup.topEquiv_symm_apply_coe]))

variable {K} in
/-- **The normalization of the local invariant**: a class inflated from an unramified extension
`E` of `K` inside `Kˢ` has invariant its invariant `unramifiedInv K E` in the layer
`H²(Gal(E/K), Eˣ)`. -/
@[simp]
theorem invMap_relBrInfl (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsGalois K E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [ValuativeExtension K E] [IsUnramified K E]
    (y : groupCohomology (Rep.ofMulDistribMulAction Gal(E/K) Eˣ) 2) :
    invMap K (relBrInfl K E E.val y) = unramifiedInv K E y :=
  (invMap_eq_unramifiedBrInv K _ _).trans (unramifiedBrInv_relBrInfl E y)

/-- The local invariant of a class inflated from a finite unramified Galois extension `L/K`,
embedded in `Kˢ` by an arbitrary `ι`, is its invariant `unramifiedInv K L` in the layer
`H²(Gal(L/K), Lˣ)`. -/
theorem invMap_relBrInfl_unramified (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    [IsGalois K L] [IsUnramified K L] (ι : L →ₐ[K] SeparableClosure K)
    (y : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2) :
    invMap K (relBrInfl K L ι y) = unramifiedInv K L y := by
  -- Transport `y` to the image `E = ι(L)`, an unramified layer inside `Kˢ`.
  let E := ι.fieldRange
  let e : L ≃ₐ[K] E := ι.equivFieldRange
  let _ : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  let _ := finiteExtensionValuativeRel K E
  let _ := finiteExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := finiteExtension_valuativeExtension K E
  have : IsGalois K E := IsGalois.of_algEquiv e
  have : IsUnramified K E := IsUnramified.of_algEquiv e
  let _ : Algebra L E := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algHom e.toAlgHom
  have : ValuativeExtension L E := e.toAlgHom.valuativeExtension
  have hι : E.val.comp (IsScalarTower.toAlgHom K L E) = ι :=
    AlgHom.ext fun x => AlgHom.equivFieldRange_apply_coe ι x
  rw [← unramifiedInv_map K L E y, ← invMap_relBrInfl E, relBrInfl_map, hι]

/-! ### Restriction and corestriction -/

section Restriction

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] (σ : L →ₐ[K] SeparableClosure K)

/-- The unramified extension of degree `f` of `L` inside its separable closure. -/
local notation "𝓥" f:max => unramifiedExtension L (SeparableClosure L) f

/-- **The restriction square of the local invariant**: restriction of Brauer classes along a
finite extension `L/K` of nonarchimedean local fields multiplies the invariant by the degree,
`inv_L (res x) = [L : K] · inv_K x`. -/
@[simp]
theorem invMap_brRes (x : Br K) :
    invMap L (brRes K L σ x) = Module.finrank K L • invMap K x := by
  -- `x` is inflated from the unramified extension `K_f/K` of some degree `f`. Its restriction is
  -- inflated from the unramified extension `L_f/L` of degree `f`, which contains the image of
  -- `K_f` under the identification `Kˢ ≃ Lˢ`, and the base change from `K_f/K` to `L_f/L`
  -- multiplies the unramified invariant by `[L : K]`.
  obtain ⟨f, y, rfl⟩ := (mem_unramifiedBr_iff K).1 (unramifiedBr_eq_top K ▸ AddSubgroup.mem_top x)
  let ψ : SeparableClosure K ≃ₐ[K] SeparableClosure L :=
    AlgEquiv.ofCommutes (e := (separableClosureRingEquiv K L σ).symm)
      (separableClosureRingEquiv_symm_algebraMap_base K L σ)
  have hψ (e : 𝓤 f) : ψ (e : SeparableClosure K) ∈ 𝓥 f :=
    unramifiedExtension_le_restrictScalars_unramifiedExtension (K := K) L f
      (map_unramifiedExtension_le f ψ.toAlgHom ((mem_map _).2 ⟨e, e.property, rfl⟩))
  -- The embedding `K_f → L_f` induced by `ψ`.
  let ι : 𝓤 f →ₐ[K] 𝓥 f :=
    (ψ.toAlgHom.comp (𝓤 f).val).codRestrict ((𝓥 f).restrictScalars K).toSubalgebra hψ
  let _ : Algebra (𝓤 f) (𝓥 f) := ι.toAlgebra
  have : IsScalarTower K (𝓤 f) (𝓥 f) := .of_algebraMap_eq fun c => (ι.commutes c).symm
  -- The canonical structures of nonarchimedean local field on `K_f` and `L_f`.
  let _ := finiteExtensionValuativeRel K (𝓤 f)
  let _ := finiteExtensionNormedFieldTopology K (𝓤 f)
  have := finiteExtension_isNonarchimedeanLocalField K (𝓤 f)
  have := finiteExtension_valuativeExtension K (𝓤 f)
  have : IsUnramified K (𝓤 f) := isUnramified_unramifiedExtension
  let _ := finiteExtensionValuativeRel L (𝓥 f)
  let _ := finiteExtensionNormedFieldTopology L (𝓥 f)
  have := finiteExtension_isNonarchimedeanLocalField L (𝓥 f)
  have := finiteExtension_valuativeExtension L (𝓥 f)
  have : IsUnramified L (𝓥 f) := isUnramified_unramifiedExtension
  have : ValuativeExtension K (𝓥 f) := ValuativeExtension.trans K L (𝓥 f)
  have : ValuativeExtension (𝓤 f) (𝓥 f) := ι.valuativeExtension
  rw [← brBaseChange_eq_brRes K L σ,
    brBaseChange_relBrInfl K L (𝓤 f) (𝓥 f) (𝓤 f).val (𝓥 f).val y, invMap_relBrInfl,
    invMap_relBrInfl, unramifiedInv_map_baseChange]

/-- **Restriction of Brauer classes along a finite extension of nonarchimedean local fields is
surjective**, since multiplication by `[L : K]` is surjective on `ℚ/ℤ`. -/
theorem brRes_surjective : Function.Surjective (brRes K L σ) := by
  have := finite_of_valuativeExtension K L
  have hn : (Module.finrank K L : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  intro y
  obtain ⟨q, hq⟩ := IsDivisibleBy.surjective_smul _ ℤ hn (invMap L y)
  refine ⟨(invMap K).symm q, (invMap L).injective ?_⟩
  rw [invMap_brRes, AddEquiv.apply_symm_apply, ← natCast_zsmul]
  exact hq

/-- **The corestriction square of the local invariant**: corestriction of Brauer classes along a
finite extension `L/K` of nonarchimedean local fields preserves the invariant,
`inv_K (cor y) = inv_L y`. -/
@[simp]
theorem invMap_brCor [FiniteDimensional K L] (y : Br L) :
    invMap K (brCor K L σ y) = invMap L y := by
  obtain ⟨x, rfl⟩ := brRes_surjective K L σ y
  rw [brCor_brRes, map_nsmul, invMap_brRes]

/-- **Corestriction of Brauer classes along a finite extension of nonarchimedean local fields is
bijective**, since it preserves the invariant. -/
theorem brCor_bijective [FiniteDimensional K L] : Function.Bijective (brCor K L σ) := by
  have h : ⇑(brCor K L σ) = (invMap K).symm ∘ invMap L :=
    funext fun y => (invMap K).eq_symm_apply.2 (invMap_brCor K L σ y)
  rw [h]
  exact (invMap K).symm.bijective.comp (invMap L).bijective

end Restriction

end TauCeti.ClassFieldTheory
