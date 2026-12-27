/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassField
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
public import Mathlib.NumberTheory.NumberField.Basic
public import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.Formation

/-!
# Galois groups of the fixed fields of a layer

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, files
`TauCeti/NumberTheory/ClassFieldTheory/ClassField.lean`,
`TauCeti/NumberTheory/ClassFieldTheory/UnitsLayer.lean`.
Includes the relative fixed-field results and the evaluation of the Galois group
equivalence at a point of the image field.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open IntermediateField

/-! ### The fixed fields of an arbitrary layer -/

section FixedField

variable {F : Type} [Field F] (Lay : NormalLayer (AbsoluteGaloisGroup F))
  {E L : IntermediateField F (SeparableClosure F)} [Algebra E L]
  [IsScalarTower E L (SeparableClosure F)]

namespace NormalLayer

/-- The ground subgroup of a layer with fixed field `E`, read as `Gal(Fˢ/E)`. -/
private def groundEquivOfFixedField (hE : fixedField Lay.ground.toSubgroup = E) :
    Lay.ground ≃* Gal(SeparableClosure F/E) :=
  (MulEquiv.subgroupCongr (toSubgroup_eq_fixingSubgroup_of_fixedField_eq hE)).trans
    E.fixingSubgroupEquiv

private theorem groundEquivOfFixedField_apply (hE : fixedField Lay.ground.toSubgroup = E)
    (g : Lay.ground) (x : SeparableClosure F) :
    Lay.groundEquivOfFixedField hE g x = (g : AbsoluteGaloisGroup F) x :=
  (rfl)

/-- An element of the ground subgroup lies in the top subgroup exactly when it fixes the fixed
field of the top subgroup pointwise. -/
private theorem mem_relativeTop_iff (hL : fixedField Lay.top.toSubgroup = L) (g : Lay.ground) :
    g ∈ Lay.relativeTop ↔ ∀ x : L, (g : AbsoluteGaloisGroup F) x = x := by
  rw [Subgroup.mem_subgroupOf, toSubgroup_eq_fixingSubgroup_of_fixedField_eq hL,
    IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x ↦ h x x.2, fun h x hx ↦ h ⟨x, hx⟩⟩

/-- Read in `Gal(Fˢ/E)`, the top subgroup of the layer is the subgroup fixing `L`. -/
private theorem fixingSubgroup_fieldRange (hE : fixedField Lay.ground.toSubgroup = E)
    (hL : fixedField Lay.top.toSubgroup = L) :
    (IsScalarTower.toAlgHom E L (SeparableClosure F)).fieldRange.fixingSubgroup =
      Lay.relativeTop.map (Lay.groundEquivOfFixedField hE) := by
  ext σ
  obtain ⟨g, rfl⟩ := (Lay.groundEquivOfFixedField hE).surjective σ
  rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, MonoidHom.coe_coe,
    MulEquiv.symm_apply_apply, Lay.mem_relativeTop_iff hL,
    IntermediateField.mem_fixingSubgroup_iff]
  simp only [AlgHom.mem_fieldRange, IsScalarTower.coe_toAlgHom', forall_exists_index,
    forall_apply_eq_imp_iff, groundEquivOfFixedField_apply, IntermediateField.algebraMap_apply]

/-- The image of `L` in `Fˢ` is Galois over `E`: its fixing subgroup is the image of the top
subgroup of the layer, normal in `Gal(Fˢ/E)`. -/
private theorem isGalois_fieldRange (hE : fixedField Lay.ground.toSubgroup = E)
    (hL : fixedField Lay.top.toSubgroup = L) :
    IsGalois E (IsScalarTower.toAlgHom E L (SeparableClosure F)).fieldRange := by
  have : IsGalois E (SeparableClosure F) := IsGalois.tower_top_of_isGalois F E _
  refine (InfiniteGalois.normal_iff_isGalois _).1 ?_
  rw [Lay.fixingSubgroup_fieldRange hE hL]
  exact Subgroup.Normal.map inferInstance _ (Lay.groundEquivOfFixedField hE).surjective

/-- **A layer is Galois on fixed fields**: if the ground and top subgroups of a layer `V ◁ U` of
`G_F` have fixed fields `E` and `L`, then `L/E` is a Galois extension. -/
theorem isGalois_of_fixedField (hE : fixedField Lay.ground.toSubgroup = E)
    (hL : fixedField Lay.top.toSubgroup = L) : IsGalois E L :=
  have := Lay.isGalois_fieldRange hE hL
  IsGalois.of_algEquiv (IsScalarTower.toAlgHom E L (SeparableClosure F)).equivFieldRange.symm

/-- **The Galois group of a layer is the Galois group of its fixed fields**: if the ground and top
subgroups of a layer `V ◁ U` of `G_F` have fixed fields `E` and `L`, restriction to `L` identifies
the Galois group `U ⧸ V` of the layer with `Gal(L/E)`. -/
def galEquivOfFixedField (hE : fixedField Lay.ground.toSubgroup = E)
    (hL : fixedField Lay.top.toSubgroup = L) : Lay.Gal ≃* Gal(L/E) :=
  have : IsGalois E (SeparableClosure F) := IsGalois.tower_top_of_isGalois F E _
  have := (Lay.isGalois_fieldRange hE hL).to_normal
  (QuotientGroup.congr _ _ (Lay.groundEquivOfFixedField hE)
      (Lay.fixingSubgroup_fieldRange hE hL).symm).trans
    ((quotientFixingSubgroupEquiv E (SeparableClosure F) _).toMulEquiv.trans
      (AlgEquiv.autCongr (IsScalarTower.toAlgHom E L (SeparableClosure F)).equivFieldRange.symm))

/-- `galEquivOfFixedField` sends the class of `g` in the ground subgroup to the restriction of `g`
to `L`: its value at `x ∈ L` is `g x`. -/
@[simp]
theorem coe_galEquivOfFixedField_mk_apply (hE : fixedField Lay.ground.toSubgroup = E)
    (hL : fixedField Lay.top.toSubgroup = L) (g : Lay.ground) (x : L) :
    ((Lay.galEquivOfFixedField hE hL (g : Lay.Gal) x : L) : SeparableClosure F) =
      (g : AbsoluteGaloisGroup F) x := by
  have : IsGalois E (SeparableClosure F) := IsGalois.tower_top_of_isGalois F E _
  have := (Lay.isGalois_fieldRange hE hL).to_normal
  -- Read in `Fˢ`, a point of `L` and its image in the field range are the same point.
  have he (y : (IsScalarTower.toAlgHom E L (SeparableClosure F)).fieldRange) :
      (((IsScalarTower.toAlgHom E L (SeparableClosure F)).equivFieldRange.symm y : L) :
        SeparableClosure F) = y := by
    conv_rhs => rw [← AlgEquiv.apply_symm_apply
      (IsScalarTower.toAlgHom E L (SeparableClosure F)).equivFieldRange y]
    rw [AlgHom.equivFieldRange_apply_coe, IsScalarTower.coe_toAlgHom',
      IntermediateField.algebraMap_apply]
  rw [galEquivOfFixedField, MulEquiv.trans_apply, MulEquiv.trans_apply, AlgEquiv.autCongr_apply,
    AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_symm, he, QuotientGroup.congr_mk,
    ContinuousMulEquiv.toMulEquiv_eq_coe]
  simp only [ContinuousMulEquiv.coe_toMulEquiv, quotientFixingSubgroupEquiv_mk,
    AlgEquiv.restrictNormalHom_apply, AlgHom.equivFieldRange_apply_coe, IsScalarTower.coe_toAlgHom',
    IntermediateField.algebraMap_apply, groundEquivOfFixedField_apply]

end NormalLayer

end FixedField

variable {K : Type} [Field K] {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]

/-- Read on the image of `ι` through `ι.equivFieldRange`, `layerGalEquiv ι` sends the class of
`u` to the restriction of `u` to the image: its value at `x` is `u x`. -/
theorem coe_autCongr_layerGalEquiv_mk_apply (ι : L →ₐ[K] SeparableClosure K)
    (u : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ground) (x : ι.fieldRange) :
    ((ι.equivFieldRange.autCongr
        (layerGalEquiv ι (u : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).Gal)) x :
          ι.fieldRange) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x := by
  obtain ⟨y, rfl⟩ := ι.equivFieldRange.surjective x
  simp [AlgEquiv.autCongr_apply]

end TauCeti.ClassFieldTheory
