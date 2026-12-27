/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic

/-!
# The units formation over a finite extension

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Formation/Units.lean`.
Only the comparison of units formations under restriction is included.
The restriction equivalence is defined in the same file as `unitsFormation` upstream.
The `import all` here lets it unfold that definition and its coefficient equivalence.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open groupCohomology ContCohomology

variable (K : Type) [Field K]

/-! ### Restriction to a finite extension -/

section Restriction

open CategoryTheory

variable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- The homomorphism `G_L → G_K` obtained by identifying `G_L` with the subgroup fixing `σ(L)`
and including that subgroup in `G_K`. -/
def localFormationHom : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K :=
  (TauCeti.galoisSubgroup K L σ).toSubgroup.subtype.comp
    (TauCeti.galoisSubgroupEquiv K L σ).toMulEquiv.toMonoidHom

/-- The embedding `G_L → G_K` is `TauCeti.galoisSubgroupEquiv` followed by the inclusion of the
open subgroup fixing `σ(L)`. -/
theorem localFormationHom_apply (g : AbsoluteGaloisGroup L) :
    localFormationHom K L σ g = TauCeti.galoisSubgroupEquiv K L σ g :=
  (rfl)

/-- The image of the embedding `G_L → G_K` is the open subgroup of `G_K` fixing `σ(L)`. -/
theorem range_localFormationHom :
    (localFormationHom K L σ).range = (TauCeti.galoisSubgroup K L σ).toSubgroup := by
  ext g
  refine ⟨?_, fun hg => ⟨(TauCeti.galoisSubgroupEquiv K L σ).symm ⟨g, hg⟩, ?_⟩⟩
  · rintro ⟨h, rfl⟩
    exact (TauCeti.galoisSubgroupEquiv K L σ h).2
  · rw [localFormationHom_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The embedding of absolute Galois groups underlying restriction of the units formation is
continuous. -/
theorem continuous_localFormationHom : Continuous (localFormationHom K L σ) :=
  continuous_subtype_val.comp (TauCeti.galoisSubgroupEquiv K L σ).continuous_toFun

/-- The embedding of absolute Galois groups underlying restriction of the units formation is
injective. -/
theorem injective_localFormationHom : Function.Injective (localFormationHom K L σ) :=
  Subtype.val_injective.comp (TauCeti.galoisSubgroupEquiv K L σ).injective

/-- The embedding of absolute Galois groups underlying restriction of the units formation is an
open map. -/
theorem isOpenMap_localFormationHom : IsOpenMap (localFormationHom K L σ) :=
  (TauCeti.galoisSubgroup K L σ).isOpen.isOpenMap_subtype_val.comp
    (TauCeti.galoisSubgroupEquiv K L σ).isOpenMap

/-- **The inverse of the embedding `G_L → G_K` on a subgroup of the image of `U ≤ G_L`**: the
continuous homomorphism `U' → U`, for `U' ≤ U.map (localFormationHom K L σ)`, given by the
inverse of `TauCeti.galoisSubgroupEquiv` (`localFormationHom_localFormationHomInv`). -/
def localFormationHomInv {U : Subgroup (AbsoluteGaloisGroup L)}
    {U' : Subgroup (AbsoluteGaloisGroup K)} (h : U' ≤ U.map (localFormationHom K L σ)) :
    U' →ₜ* U where
  toMonoidHom := ((TauCeti.galoisSubgroupEquiv K L σ).symm.toMulEquiv.toMonoidHom.comp
      (Subgroup.inclusion (h.trans ((Subgroup.map_le_range _ U).trans
        (range_localFormationHom K L σ).le)))).codRestrict U
    fun u => by
      obtain ⟨v, hv, hvu⟩ := h u.2
      have hu : Subgroup.inclusion (h.trans ((Subgroup.map_le_range _ U).trans
          (range_localFormationHom K L σ).le)) u = TauCeti.galoisSubgroupEquiv K L σ v :=
        Subtype.ext (hvu.symm.trans (localFormationHom_apply K L σ v))
      simpa [hu] using hv
  continuous_toFun := ((TauCeti.galoisSubgroupEquiv K L σ).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- On underlying elements, `localFormationHomInv` is the inverse of
`TauCeti.galoisSubgroupEquiv`. -/
theorem localFormationHomInv_apply_coe {U : Subgroup (AbsoluteGaloisGroup L)}
    {U' : Subgroup (AbsoluteGaloisGroup K)} (h : U' ≤ U.map (localFormationHom K L σ))
    (u : U') :
    (localFormationHomInv K L σ h u : AbsoluteGaloisGroup L) =
      (TauCeti.galoisSubgroupEquiv K L σ).symm
        ⟨u, (h.trans ((Subgroup.map_le_range _ U).trans (range_localFormationHom K L σ).le)) u.2⟩ :=
  (rfl)

/-- `localFormationHomInv` is a right inverse of the embedding `G_L → G_K`. -/
@[simp]
theorem localFormationHom_localFormationHomInv {U : Subgroup (AbsoluteGaloisGroup L)}
    {U' : Subgroup (AbsoluteGaloisGroup K)} (h : U' ≤ U.map (localFormationHom K L σ))
    (u : U') : localFormationHom K L σ (localFormationHomInv K L σ h u) = u := by
  simp [localFormationHomInv, localFormationHom_apply]

/-- The additive equivalence on the coefficient modules underlying restriction of the units
formation along `L/K`. It sends a unit of `Kˢ` to its image in `Lˢ` under the inverse of the
chosen identification `Lˢ ≃ Kˢ`. -/
def localFormationCoeffEquiv : UnitsCoeff K ≃+ UnitsCoeff L :=
  (Units.mapEquiv (separableClosureRingEquiv K L σ).symm.toMulEquiv).toAdditive

omit [FiniteDimensional K L] in
/-- The inverse of the coefficient equivalence sends a unit of `Lˢ` to its image in `Kˢ` under the
chosen identification `Lˢ ≃ Kˢ`. -/
@[simp↓ high]
theorem toMul_localFormationCoeffEquiv_symm_apply (y : UnitsCoeff L) :
    ((localFormationCoeffEquiv K L σ).symm y).toMul =
      Units.map (separableClosureRingEquiv K L σ).toMonoidHom y.toMul :=
  (rfl)

/-- The coefficient equivalence underlying `localFormationRestrict` is equivariant for the
embedding `G_L → G_K`. -/
@[simp]
theorem localFormationCoeffEquiv_smul (g : AbsoluteGaloisGroup L) (x : UnitsCoeff K) :
    localFormationCoeffEquiv K L σ ((localFormationHom K L σ g) • x) =
      g • localFormationCoeffEquiv K L σ x := by
  refine Additive.toMul.injective (Units.ext ?_)
  simp [localFormationCoeffEquiv, localFormationHom, AlgEquiv.smul_units_def,
    TauCeti.galoisSubgroupEquiv_apply]

/-- **Restriction of the units formation to a finite extension.** A `K`-embedding
`σ : L →ₐ[K] Kˢ` identifies `G_L` with the open subgroup of `G_K` fixing `σ(L)`. After restricting
the `G_K`-representation `(Kˢ)ˣ` along this embedding, the inverse of
`separableClosureRingEquiv K L σ : Lˢ ≃+* Kˢ` identifies it with the `G_L`-representation
`(Lˢ)ˣ`. This is the coefficient comparison used to regard a finite layer over `L` as a layer of
the formation over `K`. -/
def localFormationRestrict :
    TopRep.res (localFormationHom K L σ) (unitsFormation K).module ≅
      (unitsFormation L).module := by
  let e : UnitsCoeff K ≃ₗ[ℤ] UnitsCoeff L :=
    (localFormationCoeffEquiv K L σ).toIntLinearEquiv
  let ec : UnitsCoeff K ≃L[ℤ] UnitsCoeff L :=
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let er :
      (TopRep.res (localFormationHom K L σ) (unitsFormation K).module).ρ.Equiv
        (unitsFormation L).module.ρ :=
    ContRepresentation.Equiv.mk ec fun g => ContinuousLinearMap.ext fun x =>
      localFormationCoeffEquiv_smul K L σ g x
  exact
    { hom := TopRep.ofHom er.toContIntertwiningMap
      inv := TopRep.ofHom er.symm.toContIntertwiningMap
      hom_inv_id := by
        apply TopRep.hom_ext
        ext x
        exact er.symm_apply_apply x
      inv_hom_id := by
        apply TopRep.hom_ext
        ext x
        exact er.apply_symm_apply x }

/-- `localFormationRestrict` sends a coefficient `x ∈ (Kˢ)ˣ` to its image in `(Lˢ)ˣ` under the
inverse identification of separable closures. -/
@[simp]
theorem localFormationRestrict_hom_apply (x : UnitsCoeff K) :
    (dsimp% only
      ((localFormationRestrict K L σ).hom (unitsCoeffEquivUnitsFormation K x) :
        (unitsFormation L).module.V)) =
      unitsCoeffEquivUnitsFormation L (localFormationCoeffEquiv K L σ x) :=
  (rfl)

/-- The inverse of `localFormationRestrict` sends a coefficient `y ∈ (Lˢ)ˣ` along the chosen
identification `Lˢ ≃ Kˢ`. -/
@[simp]
theorem localFormationRestrict_inv_apply (y : UnitsCoeff L) :
    (dsimp% only
      ((localFormationRestrict K L σ).inv (unitsCoeffEquivUnitsFormation L y) :
        (unitsFormation K).module.V)) =
      unitsCoeffEquivUnitsFormation K ((localFormationCoeffEquiv K L σ).symm y) :=
  (rfl)

end Restriction

end TauCeti.ClassFieldTheory
