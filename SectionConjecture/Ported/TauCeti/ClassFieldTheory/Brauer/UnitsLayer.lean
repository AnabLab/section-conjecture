/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Formation
import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.Inflation
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.RelBrCocycle

/-!
# Inflation from the layer of a finite Galois extension into the Brauer group

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/UnitsLayer.lean`.
Uses the earlier inflation and relative Brauer cocycle ports without the module system.
Includes the restriction formula and coefficient and cohomology identifications from
`TauCeti/NumberTheory/ClassFieldTheory/UnitsLayer.lean` at the same revision.
The proof of the inverse law supplies the equivalence explicitly.

For a finite Galois extension `L/K` presented by an embedding `ι : L →ₐ[K] Kˢ`, the layer of
`TauCeti.ClassFieldTheory.unitsFormation K` cut out by `L` has two inflations into `Br K`: the
layer inflation `brInfl`, and the relative inflation `relBrInfl K L ι` of the concrete Galois
cohomology `H²(Gal(L/K), Lˣ)`. This file proves that the identification
`TauCeti.ClassFieldTheory.layerCohomologyEquiv ι` of the two cohomology groups intertwines them.
Nothing here uses that `K` is local.

## Main results

* `TauCeti.ClassFieldTheory.embeddedUnitsEquivInvariants_layerCoefficientEquiv`: the concrete
  coefficient comparison agrees with the embedding of `Lˣ` into `(Kˢ)ˣ`.
* `TauCeti.ClassFieldTheory.relBrInfl_layerCohomologyEquiv`: the concrete cohomology
  identification of the layer is compatible with inflation into `Br K`.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §1.
* J.-P. Serre, *Local Fields*, Chapter X, §1.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open IntermediateField

variable {K : Type} [Field K]

/-! ### Cohomology -/

section Cohomology

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- `(layerGalEquiv ι).symm` sends the restriction of `σ ∈ G_K` along `ι` to the class of `σ` in
`G_K ⧸ V`, read in the Galois group of the layer. -/
theorem layerGalEquiv_symm_restrictNormalHom (ι : L →ₐ[K] SeparableClosure K)
    (σ : AbsoluteGaloisGroup K) :
    (layerGalEquiv ι).symm (ι.restrictNormalHom σ) =
      (NormalLayer.galOfOpenNormalEquiv (fixingOpenNormalSubgroup K L)).symm
        (σ : AbsoluteGaloisGroup K ⧸ (fixingOpenNormalSubgroup K L).toSubgroup) := by
  rw [MulEquiv.symm_apply_eq, layerGalEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    quotientFixingSubgroupFieldRangeEquiv_mk]

/-- The coefficient identification from the representation of the layer of `L` to the standard
Galois representation on `Lˣ`. -/
noncomputable def layerCoefficientEquiv (ι : L →ₐ[K] SeparableClosure K) :
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).rep (unitsFormation K) ≃ₗ[ℤ]
      Rep.ofMulDistribMulAction Gal(L/K) Lˣ :=
  (unitsLevelEquiv ι
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup (K := K) ι)).symm.toIntLinearEquiv

/-- The coefficient identification inverts `unitsLevelEquiv`. -/
@[simp]
theorem layerCoefficientEquiv_unitsLevelEquiv (ι : L →ₐ[K] SeparableClosure K)
    (y : Additive Lˣ) :
    layerCoefficientEquiv ι
        (unitsLevelEquiv ι (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι) y) = y :=
  AddEquiv.symm_apply_apply (unitsLevelEquiv ι
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)) y

/-- Reading the concrete coefficient of a layer element through `ι` recovers its value in the
separable closure. -/
theorem layerCoefficientEquiv_apply_coe (ι : L →ₐ[K] SeparableClosure K)
    (x : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).rep (unitsFormation K)) :
    Additive.ofMul (Units.map (ι : L →* SeparableClosure K)
        (Rep.toAdditive (layerCoefficientEquiv ι x)).toMul) =
      (unitsCoeffEquivUnitsFormation K).symm
        ((x : (unitsFormation K).level
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).top) :
            (unitsFormation K).toRep.V) := by
  apply (unitsCoeffEquivUnitsFormation K).eq_symm_apply.2
  rw [← unitsLevelEquiv_apply_coe ι
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)]
  exact congrArg Subtype.val ((unitsLevelEquiv ι
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)).apply_symm_apply x)

/-- The coefficient identification intertwines the layer action with the concrete Galois
action. -/
theorem layerCoefficientEquiv_ρ (ι : L →ₐ[K] SeparableClosure K)
    (γ : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).Gal)
    (x : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).rep (unitsFormation K)) :
    layerCoefficientEquiv ι
        (((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).rep
          (unitsFormation K)).ρ γ x) =
      (Rep.ofMulDistribMulAction Gal(L/K) Lˣ).ρ (layerGalEquiv ι γ)
        (layerCoefficientEquiv ι x) := by
  obtain ⟨y, rfl⟩ := (unitsLevelEquiv ι
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup (K := K) ι)).surjective x
  rw [rep_ρ_unitsLevelEquiv, layerCoefficientEquiv_unitsLevelEquiv,
    layerCoefficientEquiv_unitsLevelEquiv, Rep.ofMulDistribMulAction_ρ_apply_apply]

/-- The morphism of representations underlying `layerCohomologyEquiv`. -/
noncomputable def layerCoefficientHom (ι : L →ₐ[K] SeparableClosure K) :
    Rep.res (layerGalEquiv ι).symm
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).rep (unitsFormation K)) ⟶
      Rep.ofMulDistribMulAction Gal(L/K) Lˣ :=
  Rep.ofHom ⟨(layerCoefficientEquiv ι).toLinearMap, fun h => LinearMap.ext fun x => by
    -- This is `layerCoefficientEquiv_ρ` at `(layerGalEquiv ι).symm h`, read through the
    -- `Rep.res`, `Rep.of` and `LinearMap.comp` wrappers. These agree definitionally, but their
    -- module instances differ syntactically, so `rw` and `simp` cannot unfold them.
    refine (layerCoefficientEquiv_ρ ι ((layerGalEquiv ι).symm h) x).trans ?_
    rw [MulEquiv.apply_symm_apply]
    rfl⟩

/-- The representation morphism underlying the layer comparison is the coefficient
identification. -/
@[simp]
theorem layerCoefficientHom_apply (ι : L →ₐ[K] SeparableClosure K)
    (x : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).rep (unitsFormation K)) :
    (layerCoefficientHom ι).hom x = layerCoefficientEquiv ι x :=
  (rfl)

/-- **The cohomology of the layer of `L` is the ordinary Galois cohomology of `L/K`**:
restriction along `ι` identifies the layer Galois group with `Gal(L/K)`, while
`unitsLevelEquiv` identifies the layer coefficients with `Lˣ`. -/
noncomputable def layerCohomologyEquiv (ι : L →ₐ[K] SeparableClosure K) (n : ℕ) :
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (unitsFormation K) n ≃+
      groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) n :=
  (groupCohomology.mapIso
    (A := Rep.ofMulDistribMulAction Gal(L/K) Lˣ)
    (B := (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).rep (unitsFormation K))
    (layerGalEquiv (K := K) (L := L) ι)
    (layerCoefficientEquiv ι)
    (fun γ => LinearMap.ext fun x => layerCoefficientEquiv_ρ ι γ x)
    n).toLinearEquiv.toAddEquiv

/-- `layerCohomologyEquiv` is induced by the concrete group and coefficient identifications. -/
theorem layerCohomologyEquiv_apply (ι : L →ₐ[K] SeparableClosure K) (n : ℕ)
    (x : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (unitsFormation K) n) :
    layerCohomologyEquiv ι n x =
      groupCohomology.map (layerGalEquiv ι).symm (layerCoefficientHom ι) n x := by
  rfl

/-- A ground-field unit, viewed in the layer and then in `Lˣ`, is its image under the algebra
map `K → L`. -/
theorem layerCoefficientEquiv_groundLevel (ι : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    Rep.toAdditive (layerCoefficientEquiv ι
      (((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).groundLevelEquiv
        (unitsFormation K)).symm
          (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
            (fixedField_ground_ofOpenNormal K (fixingOpenNormalSubgroup K L))
            (Additive.ofMul a)))) =
      Additive.ofMul (Units.map (algebraMap K L : K →* L) a) := by
  apply Additive.toMul.injective
  apply Units.map_injective (f := (ι : L →* SeparableClosure K)) ι.injective
  have hx := layerCoefficientEquiv_apply_coe ι
    (((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).groundLevelEquiv
      (unitsFormation K)).symm
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_ground_ofOpenNormal K (fixingOpenNormalSubgroup K L))
          (Additive.ofMul a)))
  have hx' := congrArg Additive.toMul hx
  rw [toMul_ofMul] at hx'
  rw [hx']
  rw [NormalLayer.groundLevelEquiv_symm_apply_coe]
  have he :
      (unitsCoeffEquivUnitsFormation K).symm
          (((unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
            (fixedField_ground_ofOpenNormal K (fixingOpenNormalSubgroup K L))
            (Additive.ofMul a) :
              (unitsFormation K).level
                (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ground) :
            (unitsFormation K).toRep.V)) =
        Additive.ofMul (Units.map
          (Algebra.ofId K (SeparableClosure K) : K →* SeparableClosure K) a) := by
    apply (unitsCoeffEquivUnitsFormation K).injective
    rw [AddEquiv.apply_symm_apply, unitsLevelEquiv_apply_coe]
    simp only [toMul_ofMul]
  rw [he]
  apply Units.ext
  simp only [toMul_ofMul, Units.coe_map, MonoidHom.coe_coe, Algebra.ofId_apply,
    AlgHom.commutes]

end Cohomology

end TauCeti.ClassFieldTheory

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The concrete coefficient comparison agrees with the embedding of `Lˣ` into the units of the
separable closure. -/
theorem embeddedUnitsEquivInvariants_layerCoefficientEquiv
    (ι : L →ₐ[K] SeparableClosure K)
    (x : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).rep (unitsFormation K)) :
    ((embeddedUnitsEquivInvariants K L ι
        (Rep.toAdditive (layerCoefficientEquiv ι x)) :
      FixedPoints.addSubgroup ι.fieldRange.fixingSubgroup (UnitsCoeff K)) : UnitsCoeff K) =
      (unitsCoeffEquivUnitsFormation K).symm
        ((x : (unitsFormation K).level
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).top) :
            (unitsFormation K).toRep.V) := by
  rw [embeddedUnitsEquivInvariants_apply]
  apply Additive.toMul.injective
  rw [toMul_coe_embeddedUnitsInvariants]
  exact congrArg Additive.toMul (layerCoefficientEquiv_apply_coe ι x)

/-- The concrete cohomology identification of a finite Galois layer is compatible with inflation
into the Brauer group. -/
theorem relBrInfl_layerCohomologyEquiv (ι : L →ₐ[K] SeparableClosure K)
    (x : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (unitsFormation K) 2) :
    relBrInfl K L ι (layerCohomologyEquiv ι 2 x) =
      brInfl (fixingOpenNormalSubgroup K L) x := by
  induction x using groupCohomology.H2_induction_on with
  | h c =>
    rw [layerCohomologyEquiv_apply, groupCohomology.H2π_comp_map_apply, relBrInfl_H2π]
    symm
    apply brInfl_H2π
    intro g h
    rw [relBrCocycle_apply, _root_.TauCeti.groupCohomology.mapCocycles₂_apply,
      layerCoefficientHom_apply]
    simp only [MonoidHom.coe_coe, layerGalEquiv_symm_restrictNormalHom]
    exact embeddedUnitsEquivInvariants_layerCoefficientEquiv K L ι (c _)

end TauCeti.ClassFieldTheory
