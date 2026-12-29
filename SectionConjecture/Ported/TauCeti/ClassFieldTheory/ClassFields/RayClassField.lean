/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.GlobalExistence.Correspondence
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.GlobalExistence.NormLimitation
import SectionConjecture.Ported.TauCeti.FieldTheory.Galois.Abelian.Equiv
import SectionConjecture.Ported.TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

/-!
# Ray class fields and the Hilbert class field

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/NumberTheory/ClassFieldTheory/ClassFields/RayClassField.lean`.
Excerpts for the Hilbert tower and the principal ideal theorem. We include the construction,
maximality, norm and ramification results used in the tower. We derive finite index from the
ray class quotient and identify the fixing field directly using the pinned Galois correspondence.
The types underlying an intermediate field and its restriction of scalars agree definitionally.
Uses earlier ports without the module system.
-/

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti.ClassFieldTheory

section

variable {K : Type} [Field K] [NumberField K]

/-! ### The ray class field -/

/-- The ray subgroup of a modulus, as an open subgroup of finite index of the idele class group:
the source carrier of the global class-field correspondence. -/
def rayNormSubgroup (𝔪 : Modulus K) : GlobalNormSubgroups K :=
  ⟨⟨raySubgroup 𝔪, isOpen_raySubgroup 𝔪⟩, by
    change (raySubgroup 𝔪).FiniteIndex
    rw [← ker_rayClassQuotient]
    infer_instance⟩

/-- The subgroup underlying `rayNormSubgroup 𝔪` is the ray subgroup of `𝔪`. -/
@[simp]
theorem rayNormSubgroup_toSubgroup (𝔪 : Modulus K) :
    (rayNormSubgroup 𝔪).val.toSubgroup = raySubgroup 𝔪 :=
  (rfl)

/-- **The ray class field of a modulus** `𝔪` of a number field `K`: the class field in `Kˢ` of
the ray subgroup of `𝔪` under the global class-field correspondence, that is, the unique finite
abelian extension of `K` in `Kˢ` whose idele-class norm group is the ray subgroup of `𝔪`
(`range_ideleClassNormMap_rayClassField`). -/
def rayClassField (𝔪 : Modulus K) : IntermediateField K (SeparableClosure K) :=
  classField K (globalClassField (rayNormSubgroup 𝔪)).val

/-- The ray class field of `𝔪` is the class field of the value of the global correspondence at the
ray subgroup of `𝔪`. -/
theorem rayClassField_def (𝔪 : Modulus K) :
    rayClassField 𝔪 = classField K (globalClassField (rayNormSubgroup 𝔪)).val :=
  (rfl)

variable (𝔪 : Modulus K)

/-- The ray class field of `𝔪` is a finite extension of `K`. -/
instance finiteDimensional_rayClassField : FiniteDimensional K (rayClassField 𝔪) :=
  finiteDimensional_classField _

/-- The ray class field of `𝔪` is a number field. -/
instance numberField_rayClassField : NumberField (rayClassField 𝔪) :=
  numberField_classField _

/-- The ray class field of `𝔪` is an abelian extension of `K`. -/
instance isAbelianGalois_rayClassField : IsAbelianGalois K (rayClassField 𝔪) :=
  isAbelianGalois_classField_iff.2 (globalClassField (rayNormSubgroup 𝔪)).property

/-- **The norm group of the ray class field is the ray subgroup**: `N(C_{K_𝔪}) = U_𝔪`. -/
@[simp]
theorem range_ideleClassNormMap_rayClassField :
    (ideleClassNormMap K (rayClassField 𝔪) :
        IdeleClassGroup (𝓞 (rayClassField 𝔪)) (rayClassField 𝔪) →* IdeleClassGroup (𝓞 K) K).range =
      raySubgroup 𝔪 :=
  (globalNormSubgroup_eq_range_classField K _).symm.trans
    ((globalClassField_normSubgroup (rayNormSubgroup 𝔪)).trans (rayNormSubgroup_toSubgroup 𝔪))

/-- A modulus is admissible for its own ray class field. -/
@[simp]
theorem isAdmissibleModulus_rayClassField : IsAdmissibleModulus K (rayClassField 𝔪) 𝔪 :=
  isAdmissibleModulus_iff.2 (range_ideleClassNormMap_rayClassField 𝔪).ge

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

/-- **The ray class field is the largest abelian extension in which `𝔪` is admissible**: for a
finite abelian extension `L/K` of number fields and any `K`-embedding `ι` of `L` into `Kˢ`, the
modulus `𝔪` is admissible for `L/K` exactly when `ι` maps `L` into the ray class field of `𝔪`. -/
theorem isAdmissibleModulus_iff_le_rayClassField (ι : L →ₐ[K] SeparableClosure K) :
    IsAdmissibleModulus K L 𝔪 ↔ ι.fieldRange ≤ rayClassField 𝔪 := by
  have hL : classField K (fixingOpenNormalSubgroup K L) = ι.fieldRange := by
    rw [classField, fixingOpenNormalSubgroup_toSubgroup ι, InfiniteGalois.fixedField_fixingSubgroup]
  have hV : (fixingOpenNormalSubgroup K L).IsAbelianClassFieldLayer := by
    rw [← isAbelianGalois_classField_iff, hL]
    exact IsAbelianGalois.of_algHom ι.equivFieldRange.symm.toAlgHom
  -- Read both norm groups as norm subgroups of layers, compare the abelian layers, and pass to
  -- their class fields, which reverses the inclusion.
  rw [isAdmissibleModulus_iff, ← globalNormSubgroup_fixingOpenNormalSubgroup,
    ← rayNormSubgroup_toSubgroup, ← globalClassField_normSubgroup,
    globalNormSubgroup_le_iff_of_isAbelian hV,
    ← classField_le_classField_iff, hL, rayClassField_def]

variable (K)

/-- **The Hilbert class field** of a number field `K`: the ray class field of the trivial modulus,
the largest abelian extension of `K` in `Kˢ` in which the trivial modulus is admissible. It is
defined for every number field, in every degree. -/
abbrev hilbertClassField : IntermediateField K (SeparableClosure K) :=
  rayClassField (Modulus.one K)

/-- **The Hilbert class field is unramified at every finite prime**: every prime of the Hilbert
class field of `K` is unramified over `𝓞 K`. -/
theorem isUnramifiedAt_hilbertClassField (w : HeightOneSpectrum (𝓞 (hilbertClassField K))) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  (isAdmissibleModulus_one_iff.1 (isAdmissibleModulus_rayClassField _)).1 w

/-- **The Hilbert class field is unramified at the infinite places**: every real place of `K`
stays real in the Hilbert class field. -/
instance isUnramifiedAtInfinitePlaces_hilbertClassField :
    IsUnramifiedAtInfinitePlaces K (hilbertClassField K) :=
  (isAdmissibleModulus_one_iff.1 (isAdmissibleModulus_rayClassField _)).2

variable {K} in
/-- **The Hilbert class field is the maximal unramified abelian extension**: a finite abelian
extension `L/K` of number fields, embedded in `Kˢ` by `ι`, lies in the Hilbert class field of `K`
exactly when it is unramified at every finite prime and at every infinite place. -/
theorem fieldRange_le_hilbertClassField_iff (ι : L →ₐ[K] SeparableClosure K) :
    ι.fieldRange ≤ hilbertClassField K ↔
      (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K L := by
  rw [← isAdmissibleModulus_iff_le_rayClassField, isAdmissibleModulus_one_iff]

end

section RelativeClassFields

variable (K : Type) [Field K]
  {L : Type} [Field L] [NumberField L] [Algebra K L]
  [Algebra L (SeparableClosure K)] [IsScalarTower K L (SeparableClosure K)]
  (𝔪 : Modulus L)

/-- **The ray class field of a modulus `𝔪` of `L`, realized in `SeparableClosure K`**: the normal
closure over `L` of `rayClassField 𝔪` inside `SeparableClosure K`, viewed as an intermediate field
over `K`. Because `rayClassField 𝔪` is normal over `L`, every `L`-embedding of `rayClassField 𝔪`
into `SeparableClosure K` has this field as its image (`rayClassFieldOver_eq_fieldRange`). -/
def rayClassFieldOver : IntermediateField K (SeparableClosure K) :=
  (IntermediateField.normalClosure L (rayClassField 𝔪) (SeparableClosure K)).restrictScalars K

/-- Every `L`-embedding of `rayClassField 𝔪` into `SeparableClosure K` has image
`rayClassFieldOver K 𝔪`. -/
theorem rayClassFieldOver_eq_fieldRange (ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K) :
    rayClassFieldOver K 𝔪 = ι.fieldRange.restrictScalars K :=
  congrArg (IntermediateField.restrictScalars K) (IntermediateField.normalClosure_eq_fieldRange ι)

/-- The image of `L` in `SeparableClosure K` lies inside `rayClassFieldOver K 𝔪`. -/
theorem algebraMap_mem_rayClassFieldOver (a : L) :
    algebraMap L (SeparableClosure K) a ∈ rayClassFieldOver K 𝔪 :=
  (IntermediateField.normalClosure L (rayClassField 𝔪) (SeparableClosure K)).algebraMap_mem a

/-- Canonical `K`-algebra homomorphism `L →ₐ[K] rayClassFieldOver K 𝔪`. -/
def toRayClassFieldOver : L →ₐ[K] rayClassFieldOver K 𝔪 :=
  (IsScalarTower.toAlgHom K L (SeparableClosure K)).codRestrict
    (rayClassFieldOver K 𝔪).toSubalgebra (algebraMap_mem_rayClassFieldOver K 𝔪)

/-- In `SeparableClosure K`, `toRayClassFieldOver K 𝔪` is `algebraMap L (SeparableClosure K)`. -/
@[simp]
theorem coe_toRayClassFieldOver_apply (a : L) :
    (toRayClassFieldOver K 𝔪 a : SeparableClosure K) = algebraMap L (SeparableClosure K) a :=
  (rfl)

/-- Canonical `L`-algebra structure on `rayClassFieldOver K 𝔪`, induced by
`toRayClassFieldOver K 𝔪`. Activate this as a local instance together with
`isScalarTower_left_rayClassFieldOver` and `isScalarTower_right_rayClassFieldOver` when no
compatible `Algebra L (rayClassFieldOver K 𝔪)` instance is already in scope (it is not a global
instance because for `L = K` it would compete with `IntermediateField.algebra`). -/
@[instance_reducible]
def algebraRayClassFieldOver : Algebra L (rayClassFieldOver K 𝔪) :=
  (toRayClassFieldOver K 𝔪).toRingHom.toAlgebra

section
attribute [local instance] algebraRayClassFieldOver

/-- `K → L → rayClassFieldOver K 𝔪` is a scalar tower for `algebraRayClassFieldOver K 𝔪`. -/
theorem isScalarTower_left_rayClassFieldOver :
    IsScalarTower K L (rayClassFieldOver K 𝔪) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext <|
    (IntermediateField.coe_algebraMap_apply _ x).trans
      (IsScalarTower.algebraMap_apply K L (SeparableClosure K) x)

/-- `L → rayClassFieldOver K 𝔪 → SeparableClosure K` is a scalar tower for
`algebraRayClassFieldOver K 𝔪`. -/
theorem isScalarTower_right_rayClassFieldOver :
    IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K) :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    (IntermediateField.algebraMap_apply _ (toRayClassFieldOver K 𝔪 x)).symm

end

/-- Any `L`-embedding `ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K` restricts to an `L`-algebra
isomorphism `rayClassField 𝔪 ≃ₐ[L] rayClassFieldOver K 𝔪`, for any compatible `L`-algebra
structure on `rayClassFieldOver K 𝔪`. -/
def rayClassFieldOverEquivOfAlgHom (ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K)
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    rayClassField 𝔪 ≃ₐ[L] rayClassFieldOver K 𝔪 :=
  AlgEquiv.ofRingEquiv
    (f := ι.equivFieldRange.toRingEquiv.trans <|
      (IntermediateField.equivOfEq (rayClassFieldOver_eq_fieldRange K 𝔪 ι).symm).toRingEquiv)
    fun a ↦ Subtype.ext <| (ι.commutes a).trans <|
      (IsScalarTower.algebraMap_apply L (rayClassFieldOver K 𝔪) (SeparableClosure K) a).trans
        (IntermediateField.algebraMap_apply _ _)

/-- In `SeparableClosure K`, `rayClassFieldOverEquivOfAlgHom K 𝔪 ι` acts as `ι`. -/
@[simp]
theorem coe_rayClassFieldOverEquivOfAlgHom_apply (ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K)
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] (x : rayClassField 𝔪) :
    (rayClassFieldOverEquivOfAlgHom K 𝔪 ι x : SeparableClosure K) = ι x :=
  rfl

/-- `rayClassFieldOver K 𝔪` is an abelian Galois extension of `L`. -/
instance isAbelianGalois_rayClassFieldOver [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    IsAbelianGalois L (rayClassFieldOver K 𝔪) :=
  IsAbelianGalois.of_algHom (rayClassFieldOverEquivOfAlgHom K 𝔪 IsSepClosed.lift).symm.toAlgHom

/-- `rayClassFieldOver K 𝔪` is a number field. -/
instance numberField_rayClassFieldOver : NumberField (rayClassFieldOver K 𝔪) :=
  NumberField.of_module_finite L
    (IntermediateField.normalClosure L (rayClassField 𝔪) (SeparableClosure K))

/-- **The norm group of `rayClassFieldOver K 𝔪` over `L` is `raySubgroup 𝔪`.** -/
@[simp]
theorem range_ideleClassNormMap_rayClassFieldOver
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    (ideleClassNormMap L (rayClassFieldOver K 𝔪) :
        IdeleClassGroup (𝓞 (rayClassFieldOver K 𝔪)) (rayClassFieldOver K 𝔪) →*
          IdeleClassGroup (𝓞 L) L).range = raySubgroup 𝔪 :=
  (range_ideleClassNormMap_eq_of_algEquiv
    (rayClassFieldOverEquivOfAlgHom K 𝔪 IsSepClosed.lift).symm).trans
    (range_ideleClassNormMap_rayClassField 𝔪)

/-- A modulus `𝔪` of `L` is admissible for `rayClassFieldOver K 𝔪 / L`. -/
@[simp]
theorem isAdmissibleModulus_rayClassFieldOver
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    IsAdmissibleModulus L (rayClassFieldOver K 𝔪) 𝔪 :=
  isAdmissibleModulus_iff.2 (range_ideleClassNormMap_rayClassFieldOver K 𝔪).ge

/-- An `L`-algebra isomorphism `e : SeparableClosure K ≃ₐ[L] SeparableClosure L` identifies
`rayClassFieldOver K 𝔪` with `(rayClassField 𝔪).map e.symm.toAlgHom`. -/
private theorem rayClassFieldOver_eq_map
    (e : SeparableClosure K ≃ₐ[L] SeparableClosure L) :
    rayClassFieldOver K 𝔪 = ((rayClassField 𝔪).map e.symm.toAlgHom).restrictScalars K := by
  rw [rayClassFieldOver_eq_fieldRange K 𝔪 (e.symm.toAlgHom.comp (rayClassField 𝔪).val),
    IntermediateField.fieldRange_comp_val]

private theorem restrictScalars_le_rayClassFieldOver_iff
    (F : IntermediateField L (SeparableClosure K))
    (e : SeparableClosure K ≃ₐ[L] SeparableClosure L) :
    F.restrictScalars K ≤ rayClassFieldOver K 𝔪 ↔ F.map e.toAlgHom ≤ rayClassField 𝔪 := by
  rw [rayClassFieldOver_eq_map K 𝔪 e, IntermediateField.restrictScalars_le_iff K]
  exact ⟨fun h ↦ (IntermediateField.map_mono e.toAlgHom h).trans_eq
      (IntermediateField.map_map_symm e (rayClassField 𝔪)),
    fun h ↦ (IntermediateField.map_symm_map e F).symm.trans_le
      (IntermediateField.map_mono e.symm.toAlgHom h)⟩

/-- **Universal property of `rayClassFieldOver K 𝔪`**: for a finite abelian extension `M/L` and any
`L`-embedding `ι : M →ₐ[L] SeparableClosure K`, `𝔪` is admissible for `M/L` if and only if the
image of `ι` lies in `rayClassFieldOver K 𝔪`. -/
theorem isAdmissibleModulus_iff_le_rayClassFieldOver
    {M : Type} [Field M] [NumberField M] [Algebra L M] [IsAbelianGalois L M]
    (ι : M →ₐ[L] SeparableClosure K) :
    IsAdmissibleModulus L M 𝔪 ↔ ι.fieldRange.restrictScalars K ≤ rayClassFieldOver K 𝔪 := by
  have := TauCeti.isSepClosure_tower_top K L (SeparableClosure K)
  let e := IsSepClosure.equiv L (SeparableClosure K) (SeparableClosure L)
  have hrange : (e.toAlgHom.comp ι).fieldRange = ι.fieldRange.map e.toAlgHom := by ext; simp
  rw [isAdmissibleModulus_iff_le_rayClassField 𝔪 (e.toAlgHom.comp ι), hrange,
    restrictScalars_le_rayClassFieldOver_iff K 𝔪 _ e]

/-- Every prime `w` of `rayClassFieldOver K 𝔪` lying over a prime of `𝓞 L` outside `𝔪.support` is
unramified over `𝓞 L`. -/
theorem isUnramifiedAt_rayClassFieldOver_tower_top_of_notMem_support
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)]
    {w : HeightOneSpectrum (𝓞 (rayClassFieldOver K 𝔪))}
    (hw : w.under (𝓞 L) ∉ 𝔪.support) :
    Algebra.IsUnramifiedAt (𝓞 L) w.asIdeal :=
  (isAdmissibleModulus_rayClassFieldOver K 𝔪).isUnramifiedAt_of_notMem_support hw w

/-- If `w` is a prime of `rayClassFieldOver K 𝔪` whose restriction `w.under (𝓞 L)` avoids
`𝔪.support` and is unramified over `𝓞 K`, then `w` is unramified over `𝓞 K`. -/
theorem isUnramifiedAt_rayClassFieldOver_of_notMem_support_of_isUnramifiedAt
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)]
    {w : HeightOneSpectrum (𝓞 (rayClassFieldOver K 𝔪))}
    (hw : w.under (𝓞 L) ∉ 𝔪.support)
    (hL : Algebra.IsUnramifiedAt (𝓞 K) (w.under (𝓞 L)).asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  have : IsScalarTower K L (rayClassFieldOver K 𝔪) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext <|
      (IntermediateField.coe_algebraMap_apply _ x).trans <|
        (IsScalarTower.algebraMap_apply K L (SeparableClosure K) x).trans <|
          (IsScalarTower.algebraMap_apply L (rayClassFieldOver K 𝔪) (SeparableClosure K) _).trans
            (IntermediateField.algebraMap_apply _ _)
  have : Algebra.IsUnramifiedAt (𝓞 L) w.asIdeal :=
    isUnramifiedAt_rayClassFieldOver_tower_top_of_notMem_support K 𝔪 hw
  exact Algebra.IsUnramifiedAt.comp (w.under (𝓞 L)).asIdeal w.asIdeal

/-- For `L/K` Galois and `σ ∈ Gal(Kˢ/K)`, the image of `rayClassFieldOver K 𝔪` under `σ` carries a
compatible `L`-algebra structure and is isomorphic to `rayClassField 𝔪` compatibly with `σ`'s
restriction to `L`. -/
private theorem exists_ringEquiv_map_rayClassFieldOver [IsGalois K L]
    (σ : Gal(SeparableClosure K/K)) :
    ∃ (_ : Algebra L ((rayClassFieldOver K 𝔪).map
        (σ : SeparableClosure K →ₐ[K] SeparableClosure K))),
      ∃ (_ : IsScalarTower L
          ((rayClassFieldOver K 𝔪).map (σ : SeparableClosure K →ₐ[K] SeparableClosure K))
          (SeparableClosure K)),
        ∃ g : rayClassField 𝔪 ≃+*
            (rayClassFieldOver K 𝔪).map (σ : SeparableClosure K →ₐ[K] SeparableClosure K),
          (algebraMap L
              ((rayClassFieldOver K 𝔪).map
                (σ : SeparableClosure K →ₐ[K] SeparableClosure K))).comp
            ((σ.restrictNormal L).toRingEquiv : L →+* L) =
            (g : rayClassField 𝔪 →+* _).comp (algebraMap L (rayClassField 𝔪)) := by
  let _ := algebraRayClassFieldOver K 𝔪
  have := isScalarTower_right_rayClassFieldOver K 𝔪
  let H := rayClassFieldOver K 𝔪
  let Hσ := H.map (σ : SeparableClosure K →ₐ[K] SeparableClosure K)
  have hmem (a : L) : algebraMap L (SeparableClosure K) a ∈ Hσ := by
    let b := (σ.restrictNormal L).symm a
    have hσb : (σ : SeparableClosure K →ₐ[K] SeparableClosure K)
        (algebraMap L (SeparableClosure K) b) ∈ Hσ :=
      (H.map_mem_map _).mpr (algebraMap_mem_rayClassFieldOver K 𝔪 b)
    rwa [AlgEquiv.coe_toAlgHom, ← AlgEquiv.restrictNormal_commutes σ L b,
      AlgEquiv.apply_symm_apply] at hσb
  let φL : L →+* Hσ := (algebraMap L (SeparableClosure K)).codRestrict Hσ hmem
  let instAlg : Algebra L Hσ := φL.toAlgebra
  have instTower : IsScalarTower L Hσ (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      ((IntermediateField.algebraMap_apply Hσ (φL x)).trans
        (RingHom.codRestrict_apply _ Hσ hmem x)).symm
  let ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K := IsSepClosed.lift
  let g : rayClassField 𝔪 ≃+* Hσ :=
    (rayClassFieldOverEquivOfAlgHom K 𝔪 ι).toRingEquiv.trans
      (H.equivMap (σ : SeparableClosure K →ₐ[K] SeparableClosure K)).toRingEquiv
  refine ⟨instAlg, instTower, g, RingHom.ext fun a ↦ Subtype.ext ?_⟩
  have hEq : ((algebraMap L Hσ (σ.restrictNormal L a) : Hσ) : SeparableClosure K) =
      σ ((algebraMap L H a : H) : SeparableClosure K) :=
    ((IntermediateField.algebraMap_apply Hσ _).symm.trans <|
      (IsScalarTower.algebraMap_apply L Hσ (SeparableClosure K) _).symm.trans
        (AlgEquiv.restrictNormal_commutes σ L a)).trans <|
      congrArg σ <|
        (IsScalarTower.algebraMap_apply L H (SeparableClosure K) a).trans
          (IntermediateField.algebraMap_apply H _)
  simpa [g] using hEq

/-- If `L/K` is Galois and `𝔪` remains admissible for every finite abelian extension `M/L` linked
to `rayClassField 𝔪 / L` by a `K`-algebra automorphism of `L`, then `rayClassFieldOver K 𝔪` is
Galois over `K`. -/
theorem isGalois_rayClassFieldOver_of_forall_isAdmissibleModulus [IsGalois K L]
    (hadm : ∀ {M : Type} [Field M] [NumberField M] [Algebra L M] [IsAbelianGalois L M]
      (f : Gal(L/K)) (g : rayClassField 𝔪 ≃+* M),
      (algebraMap L M).comp (f.toRingEquiv : L →+* L) =
        (g : rayClassField 𝔪 →+* M).comp (algebraMap L (rayClassField 𝔪)) →
      IsAdmissibleModulus L M 𝔪) :
    IsGalois K (rayClassFieldOver K 𝔪) := by
  have : Normal K (rayClassFieldOver K 𝔪) := by
    refine IntermediateField.normal_iff_forall_map_le'.mpr fun σ ↦ ?_
    obtain ⟨instAlg, instTower, g, hcomp⟩ := exists_ringEquiv_map_rayClassFieldOver K 𝔪 σ
    let Hσ := (rayClassFieldOver K 𝔪).map (σ : SeparableClosure K →ₐ[K] SeparableClosure K)
    have : NumberField Hσ := .of_ringEquiv _ _ g
    have : IsAbelianGalois L Hσ :=
      IsAbelianGalois.of_equiv_equiv (σ.restrictNormal L).toRingEquiv g hcomp
    have hle := (isAdmissibleModulus_iff_le_rayClassFieldOver K 𝔪
      (IsScalarTower.toAlgHom L Hσ (SeparableClosure K))).mp
        (hadm (σ.restrictNormal L) g hcomp)
    intro x hx
    exact hle ⟨⟨x, hx⟩, IntermediateField.algebraMap_apply Hσ ⟨x, hx⟩⟩
  exact {}

end RelativeClassFields

end TauCeti.ClassFieldTheory
