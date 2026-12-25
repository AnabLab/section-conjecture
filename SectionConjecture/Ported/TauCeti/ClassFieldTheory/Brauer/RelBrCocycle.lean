/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic

/-!
# Relative Brauer cocycles on the absolute Galois group

Ported from `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Basic.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`: the results of that file on `relBrCocycle`, which
the pinned version of that file lacks. The auxiliary level cocycle and its class, private in the
pinned file, are repeated here as private declarations.

For a finite normal extension `L/K` embedded in `Kˢ` by `σ`, a `2`-cocycle `c` of `Gal(L/K)` with
values in `Lˣ` gives the continuous `2`-cocycle `TauCeti.ClassFieldTheory.relBrCocycle K L σ c` of
`G_K` with values in `(Kˢ)ˣ`, whose value at `(g, h)` is the image under `σ` of
`c (g|_L, h|_L)` (`relBrCocycle_apply`). Its class is the inflation of the class of `c`
(`relBrInfl_H2π`).
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

section Relative

variable (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  [Normal K L] (σ : L →ₐ[K] SeparableClosure K)

/-- The inflation to `Gal(Kˢ/K) ⧸ Gal(Kˢ/σ(L))` of a `2`-cocycle `c` of `Gal(L/K)` with values in
`Lˣ`. -/
private def relBrLevelCocycle
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) :
    Z2 (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup)
      (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup (UnitsCoeff K)) :=
  (Z2AddEquivCocycles₂ _ _).symm (groupCohomology.mapCocycles₂
    (quotientFixingSubgroupFieldRangeEquiv K L σ).symm.symm.toMonoidHom
    (Rep.ofHom ⟨(embeddedUnitsEquivInvariants K L σ).toIntLinearEquiv.toLinearMap, fun τ => by
      induction τ using QuotientGroup.induction_on with
      | _ g =>
      refine LinearMap.ext fun b => Subtype.ext ?_
      exact (congrArg (fun τ => (embeddedUnitsEquivInvariants K L σ
        ((Rep.ofMulDistribMulAction Gal(L/K) Lˣ).ρ τ b) : UnitsCoeff K))
          (quotientFixingSubgroupFieldRangeEquiv_mk K L σ g)).trans
        (embeddedUnitsEquivInvariants_restrictNormalHom_smul K L σ g b)⟩) c)

private theorem relBrLevelCocycle_apply
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ))
    (g h : AbsoluteGaloisGroup K) :
    ((relBrLevelCocycle K L σ c).1 (g, h) : UnitsCoeff K) =
      embeddedUnitsEquivInvariants K L σ
        (Rep.toAdditive (c (σ.restrictNormalHom g, σ.restrictNormalHom h))) := by
  rw [relBrLevelCocycle]
  exact (congrArg Subtype.val (congrFun (Z2AddEquivCocycles₂_symm_coe _ _ _)
    ((g : AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup), (h : _)))).trans
    (congrArg (fun p => ((embeddedUnitsEquivInvariants K L σ (Rep.toAdditive (c p))) :
      UnitsCoeff K)) (Prod.ext (quotientFixingSubgroupFieldRangeEquiv_mk K L σ g)
        (quotientFixingSubgroupFieldRangeEquiv_mk K L σ h)))

private theorem relBrLevelEquiv_H2π
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ))
    (z : Z2 (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup)
      (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup (UnitsCoeff K)))
    (hz : ∀ g h : AbsoluteGaloisGroup K, (z.1 (g, h) : UnitsCoeff K) =
      embeddedUnitsEquivInvariants K L σ
        (Rep.toAdditive (c (σ.restrictNormalHom g, σ.restrictNormalHom h)))) :
    relBrLevelEquiv K L σ (groupCohomology.H2π _ c) = (z : H2 _ _) := by
  refine (AddEquiv.symm_apply_eq _).2 ((groupCohomology.H2π_comp_map_apply _ _ c).trans
    (Eq.trans ?_ (explicitH2IsoGroupCohomology_mk _ _ z).symm))
  refine congrArg _ (Subtype.ext (funext fun q => ?_))
  obtain ⟨⟨g⟩, ⟨h⟩⟩ := q
  exact Subtype.ext ((congrArg (fun p => ((embeddedUnitsEquivInvariants K L σ
    (Rep.toAdditive (c p))) : UnitsCoeff K)) (Prod.ext
      (quotientFixingSubgroupFieldRangeEquiv_mk K L σ g)
      (quotientFixingSubgroupFieldRangeEquiv_mk K L σ h))).trans <| (hz g h).symm.trans <|
        congrArg Subtype.val (congrFun (Z2AddEquivCocycles₂_coe _ _ z).symm ((g : _), (h : _))))

/-- **The relative Brauer cocycle** on `G_K` of a `2`-cocycle `c` of `Gal(L/K)` with values in
`Lˣ`: the inflation of `c`, read in `(Kˢ)ˣ` through `σ`. -/
def relBrCocycle
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) :
    Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K) :=
  cocyclesMap2
    (AbsoluteGaloisGroup K ⧸ (galoisOpenNormalSubgroup K L σ).toSubgroup)
    (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup (UnitsCoeff K))
    (AbsoluteGaloisGroup K) (UnitsCoeff K)
    (ContinuousMonoidHom.quotientMk (galoisOpenNormalSubgroup K L σ).toSubgroup)
    (FixedPoints.addSubgroup (galoisOpenNormalSubgroup K L σ).toSubgroup
      (UnitsCoeff K)).subtype
    (continuous_fixedPoints_addSubgroup_subtype _ _ _)
    (subtype_quotientMk_smul _ _ _)
    (relBrLevelCocycle K L σ c)

/-- **The values of the relative Brauer cocycle**: at `(g, h)`, it is the image under `σ` of
`c (g|_L, h|_L)`. -/
theorem relBrCocycle_apply
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ))
    (g h : AbsoluteGaloisGroup K) :
    ((relBrCocycle K L σ c).val (g, h) : UnitsCoeff K) =
      embeddedUnitsEquivInvariants K L σ
        (Rep.toAdditive (c (σ.restrictNormalHom g, σ.restrictNormalHom h))) := by
  rw [relBrCocycle, cocyclesMap2_apply]
  simpa only [ContinuousMonoidHom.quotientMk_apply, AddSubgroup.coe_subtype] using
    relBrLevelCocycle_apply K L σ c g h

/-- **The class of the relative Brauer cocycle** is the inflation of the class of `c`. -/
theorem relBrInfl_H2π
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) :
    relBrInfl K L σ (groupCohomology.H2π _ c) =
      unitsRepH2Equiv K (relBrCocycle K L σ c : H2 _ _) := by
  rw [relBrInfl_apply,
    relBrLevelEquiv_H2π K L σ c _ (relBrLevelCocycle_apply K L σ c),
    brLevelInfl_apply, explicitInfl2_mk]
  rfl

end Relative

end TauCeti.ClassFieldTheory
