/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.FieldArtinMap
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.Formation

/-!
# Ground levels and field norms

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/UnitsLayer.lean`.
Only the level norm comparison for a finite extension is ported here. The
ground-level equivalence comes from `TauCeti/NumberTheory/ClassFieldTheory/LocalExistence/NormSubgroup.lean`
at the same revision. Uses earlier ports without the module system.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open IntermediateField

variable {K : Type} [Field K]

/-- The only open subgroup of `G_K` whose fixed field is `K` is `G_K` itself. -/
theorem eq_top_of_fixedField_toSubgroup_eq {W : OpenSubgroup (AbsoluteGaloisGroup K)}
    (h : fixedField W.toSubgroup = (Algebra.ofId K (SeparableClosure K)).fieldRange) : W = ⊤ :=
  OpenSubgroup.toSubgroup_injective <|
    (toSubgroup_eq_fixingSubgroup_of_fixedField_eq
      (h.trans (fixedField_toSubgroup_top_eq_fieldRange K).symm)).trans
      (toSubgroup_eq_fixingSubgroup_of_fixedField_eq rfl).symm

/-! ### The norm from the level of a finite extension -/

section LevelNorm

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]

/-- **The norm from the level of a finite extension is the field norm**: if the fixed field of the
open subgroup `W` is the image of a `K`-embedding `ι : E →ₐ[K] Kˢ` of a finite extension `E/K`, and
that of `W₀ ⊇ W` is `K`, then under the identifications `unitsLevelEquiv` of the two levels with
`Eˣ` and `Kˣ`, the norm `Formation.levelNorm` from `((Kˢ)ˣ)^W` to `((Kˢ)ˣ)^{W₀}` is `N_{E/K}`. The
extension `E/K` need not be normal. -/
theorem levelNorm_unitsLevelEquiv (ι : E →ₐ[K] SeparableClosure K)
    {W W₀ : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W ≤ W₀)
    (hW : fixedField W.toSubgroup = ι.fieldRange)
    (hW₀ : fixedField W₀.toSubgroup = (Algebra.ofId K (SeparableClosure K)).fieldRange)
    (y : Additive Eˣ) :
    (unitsFormation K).levelNorm h (unitsLevelEquiv ι hW y) =
      unitsLevelEquiv (Algebra.ofId K (SeparableClosure K)) hW₀
        (Additive.ofMul (Algebra.normUnits K y.toMul)) := by
  obtain rfl : W₀ = ⊤ := eq_top_of_fixedField_toSubgroup_eq hW₀
  -- The representatives of the cosets of `W` in `G_K` are a transversal of `Gal(Kˢ/ι(E))`, so the
  -- norm is the product of the conjugates of `ι y` (`TauCeti.algebraMap_norm_eq_prod_transversal`).
  have hfix := toSubgroup_eq_fixingSubgroup_of_fixedField_eq hW
  let e := Subgroup.quotientEquivOfEq hfix
  refine Subtype.ext ?_
  rw [Formation.levelNorm_top_apply_coe, unitsLevelEquiv_apply_coe, unitsLevelEquiv_apply_coe,
    finsum_eq_sum_of_fintype]
  calc _ = ∑ q : AbsoluteGaloisGroup K ⧸ W.toSubgroup,
        unitsCoeffEquivUnitsFormation K ((q.out : AbsoluteGaloisGroup K) •
          Additive.ofMul (Units.map (ι : E →* SeparableClosure K) y.toMul)) :=
      Finset.sum_congr rfl fun q _ => (unitsCoeffEquivUnitsFormation_smul K _ _).symm
    _ = _ := by
      rw [← map_sum]
      congr 1
      refine Additive.toMul.injective (Units.ext ?_)
      simp only [toMul_sum, Units.coe_prod, Additive.toMul_smul, toMul_ofMul,
        AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_coe, Algebra.coe_normUnits,
        Algebra.ofId_apply]
      rw [algebraMap_norm_eq_prod_transversal K E ι (fun u => (e.symm u).out) (fun u => by
        rw [← Subgroup.quotientEquivOfEq_mk hfix, QuotientGroup.out_eq', Equiv.apply_symm_apply]),
        ← e.symm.prod_comp]

end LevelNorm

section Formation

variable (K : Type) [Field K]

/-- The ground level of the layer `V ◁ G_K` of the units formation is `Kˣ`, written additively.
This identification moves no element of the separable closure. -/
def localGroundEquiv (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    Additive Kˣ ≃+ (unitsFormation K).level (NormalLayer.ofOpenNormal V).ground :=
  unitsLevelEquiv (Algebra.ofId K (SeparableClosure K)) (fixedField_ground_ofOpenNormal K V)

/-- `localGroundEquiv` sends a unit of `K` to the same unit in the coefficient module of the
units formation. -/
@[simp]
theorem localGroundEquiv_apply_coe (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (x : Additive Kˣ) :
    (dsimp% only
      ((localGroundEquiv K V x : (unitsFormation K).level (NormalLayer.ofOpenNormal V).ground) :
        (unitsFormation K).toRep.V)) =
      unitsCoeffEquivUnitsFormation K
        (Additive.ofMul (Units.map (Algebra.ofId K (SeparableClosure K) :
          K →* SeparableClosure K) x.toMul)) :=
  unitsLevelEquiv_apply_coe (Algebra.ofId K (SeparableClosure K))
    (fixedField_ground_ofOpenNormal K V) x

/-- The unit `x ∈ Kˣ`, as an element of the ground level of the top layer, read in the ground level
of the layer `V ◁ G_K`, is `localGroundEquiv K V x`. -/
theorem groundEquivOfOpenNormal_unitsLevelEquiv
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) (x : Kˣ) :
    NormalLayer.groundEquivOfOpenNormal (unitsFormation K) V
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x)) =
      localGroundEquiv K V (Additive.ofMul x) :=
  Subtype.ext (by simp)

end Formation

end TauCeti.ClassFieldTheory
