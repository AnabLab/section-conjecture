/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.FieldArtinMap
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.Reciprocity
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.Restriction
import SectionConjecture.Ported.TauCeti.Euler.Shapiro

/-!
# The absolute local Artin map

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Local/ArtinMap.lean`.
This excerpt proves the comparison with the finite local Artin maps, density and
norm functoriality. The local finite map is negated to agree with the arithmetic
convention of `ClassFormation.arithmeticArtinMap` at the pin. The restriction
of absolute Galois groups comes from the existing `Euler.Shapiro` port.
The image of a representative is calculated separately for a general layer. The final
comparison of the absolute symbols closes by congruence here.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open NormalLayer

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

section Finite

variable (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Finite local reciprocity with arithmetic Frobenius normalization. The pinned
`ClassFormation.artinMap` has the opposite sign, hence the negation here. -/
def arithmeticLocalArtinMap (ι : L →ₐ[K] SeparableClosure K) :
    Additive Kˣ →+ Additive (Abelianization Gal(L/K)) :=
  -localArtinMap K L ι

theorem arithmeticLocalArtinMap_apply (ι : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    arithmeticLocalArtinMap K L ι (Additive.ofMul a) =
      MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr
        ((localClassFormation K).arithmeticArtinMap
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))
          (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
            (fixedField_ground_ofOpenNormal K (fixingOpenNormalSubgroup K L))
            (Additive.ofMul a))) := by
  rw [arithmeticLocalArtinMap, AddMonoidHom.neg_apply, localArtinMap_apply, localArtinEquiv_mk,
    ClassFormation.arithmeticArtinMap_apply, map_neg]

theorem arithmeticLocalArtinMap_eq_zero_iff (ι : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    arithmeticLocalArtinMap K L ι (Additive.ofMul a) = 0 ↔ a ∈ normGroup K L := by
  rw [arithmeticLocalArtinMap, AddMonoidHom.neg_apply, neg_eq_zero, localArtinMap_eq_zero_iff]

end Finite

/-- The **absolute local Artin map** `Kˣ →* G_K^ab` of a nonarchimedean local field `K`, into the
topological abelianization of the absolute Galois group `Gal(AlgebraicClosure K/K)`. It is the
map `ClassFormation.fieldArtinMap` of the local class formation, that is, its absolute Artin map
(`artinMap_apply`), the inverse limit of the finite local Artin maps (`artinMap_restrict`). It has
dense image (`denseRange_artinMap`). -/
def artinMap : Kˣ →* Field.absoluteGaloisGroupAbelianization K :=
  (localClassFormation K).fieldArtinMap

/-- **The absolute local Artin map is the absolute Artin map of the local class formation**: the
absolute Artin symbol of `x ∈ Kˣ`, regarded as an element of the ground level `((Kˢ)ˣ)^{G_K}`,
carried from `Gal(Kˢ/K)^ab` to `Gal(AlgebraicClosure K/K)^ab`. -/
theorem artinMap_apply (x : Kˣ) :
    artinMap K x = (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
      ((localClassFormation K).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x))).toMul :=
  (localClassFormation K).fieldArtinMap_apply x

/-- **The finite restrictions of the absolute local Artin map are the finite local Artin maps.**
If `σ ∈ Gal(AlgebraicClosure K/K)` represents the absolute Artin symbol of `x ∈ Kˣ`, then for
every finite Galois extension `L/K` embedded in the separable closure by `ι`, the Artin symbol of
`x` in `Gal(L/K)^ab` is the class of the restriction of `σ` to `L`. -/
theorem artinMap_restrict (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) (x : Kˣ) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    arithmeticLocalArtinMap K L ι (Additive.ofMul x) =
      Additive.ofMul
        (Abelianization.of (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ))) := by
  set V := fixingOpenNormalSubgroup K L
  set a := unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
    (fixedField_toSubgroup_top_eq_fieldRange K)
    (Additive.ofMul x)
  -- The absolute Artin symbol of `x` for the local class formation is the class of the
  -- restriction of `σ` to the separable closure.
  have habs : (localClassFormation K).absoluteArtinMap a =
      Additive.ofMul ((absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K) :
        TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    (localClassFormation K).absoluteArtinMap_eq_of_mk_eq_fieldArtinMap x σ hσ
  have hground : groundEquivOfOpenNormal (unitsFormation K) V a =
      unitsLevelEquiv (Algebra.ofId K (SeparableClosure K)) (fixedField_ground_ofOpenNormal K V)
        (Additive.ofMul x) :=
    Subtype.ext (by simp [a])
  have hmem : (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K) ∈
      (ofOpenNormal V).ground := by
    simp
  rw [arithmeticLocalArtinMap_apply, ← hground,
    ← (localClassFormation K).abelianizationRestrict_absoluteArtinMap, habs,
    abelianizationRestrict_mk V ⟨_, hmem⟩, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
    abelianizationCongr_of, layerGalEquiv_mk]

/-- **An Artin symbol that fixes a finite Galois extension comes from a norm.** If
`σ ∈ Gal(AlgebraicClosure K/K)` represents the absolute Artin symbol of `x ∈ Kˣ` and fixes
pointwise a finite Galois extension `M` of `K` inside the algebraic closure, then `x` is a norm
from `M`. This is `artinMap_restrict` combined with the kernel of the finite local Artin map
(`arithmeticLocalArtinMap_eq_zero_iff`). -/
theorem mem_normGroup_of_mk_eq_artinMap_of_fixes {x : Kˣ} (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x)
    (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [IsGalois K M]
    (hσM : ∀ z : M, DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ (z : AlgebraicClosure K) = z) :
    x ∈ normGroup K M := by
  -- `M` is separable over `K`, so it embeds in the separable closure.
  let ι : M →ₐ[K] SeparableClosure K :=
    M.val.codRestrict (separableClosure K (AlgebraicClosure K)).toSubalgebra
      fun z ↦ mem_separableClosure_iff.2 ((Algebra.IsSeparable.isSeparable K z).map M.val
        M.val.injective)
  have h1 : ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ) = 1 := by
    refine AlgEquiv.ext fun y ↦ ι.injective <|
      (ι.restrictNormalHom_commutes _ y).trans (Subtype.ext ?_)
    rw [AlgEquiv.one_apply]
    refine (coe_absoluteGaloisGroupRestrictEquiv_apply K σ (ι y)).trans ?_
    have hιy : ((ι y : SeparableClosure K) : AlgebraicClosure K) = y :=
      AlgHom.coe_codRestrict _ _ _ y
    rw [hιy, hσM y]
    exact hιy.symm
  rw [← arithmeticLocalArtinMap_eq_zero_iff K M ι, artinMap_restrict K M ι x σ hσ, h1, map_one, ofMul_one]

/-- **The absolute local Artin map has dense image**: it reaches every finite quotient of
`G_K^ab`, because every finite local Artin map is surjective. -/
theorem denseRange_artinMap : DenseRange (artinMap K) := by
  have hfun : ⇑(artinMap K) =
      ⇑(absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr ∘
      (fun a ↦ ((localClassFormation K).absoluteArtinMap a).toMul) ∘
      ⇑(unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_toSubgroup_top_eq_fieldRange K)) ∘
      Additive.ofMul :=
    funext (artinMap_apply K)
  rw [hfun, DenseRange, ← Function.comp_assoc,
    ((unitsLevelEquiv _ _).surjective.comp Additive.ofMul.surjective).range_comp]
  exact (ContinuousMulEquiv.surjective _).denseRange.comp
    (localClassFormation K).denseRange_absoluteArtinMap (map_continuous _)

/-! ### Norm functoriality -/

section Norm

variable {K} (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (iota : L →ₐ[K] SeparableClosure K) [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension K L] in
private theorem localLayerInclusion_mk (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (M : NormalLayer (AbsoluteGaloisGroup L))
    (T : LayerRestriction (M.localFormationMap K L iota) (ofOpenNormal V))
    (τ : M.ground)
    (hτs : localFormationHom K L iota τ ∈ (M.localFormationMap K L iota).ground) :
    T.inclusionHom ((localFormationLayerEquiv K L iota M).galEquiv.abelianizationCongr.toAdditive
      (Additive.ofMul (Abelianization.of (τ : M.Gal)))) =
    abelianizationRestrict V (Additive.ofMul ((localFormationHom K L iota τ :
      AbsoluteGaloisGroup K) : TopologicalAbelianization (AbsoluteGaloisGroup K))) := by
  refine Eq.trans ?_ (abelianizationRestrict_mk V ⟨localFormationHom K L iota τ, by simp⟩).symm
  rw [MulEquiv.toAdditive_apply_apply, toMul_ofMul, abelianizationCongr_of,
    localFormationLayerEquiv_galEquiv_mk K L iota _ _ ⟨_, hτs⟩ rfl,
    LayerRestriction.inclusionHom_of, LayerRestriction.galHom_mk]
  exact congrArg (fun w ↦ Additive.ofMul (Abelianization.of
    (QuotientGroup.mk w : (ofOpenNormal V).Gal))) (Subtype.ext (Subgroup.coe_inclusion _ _))

/-- The norm functoriality of the absolute Artin maps of the local class formations of `L` and
`K`, read in the finite quotient of `G_K^ab` cut out by an open normal subgroup
`V ≤ Gal(Kˢ/iota(L))`. -/
private theorem abelianizationRestrict_absoluteArtinMap_normUnits
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (hV : V ≤ (galoisSubgroup K L iota).toSubgroup) (x : Lˣ) (τ : AbsoluteGaloisGroup L)
    (hτ : (localClassFormation L).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId L (SeparableClosure L))
          (fixedField_toSubgroup_top_eq_fieldRange L)
          (Additive.ofMul x)) =
      Additive.ofMul (τ : TopologicalAbelianization (AbsoluteGaloisGroup L))) :
    abelianizationRestrict V ((localClassFormation K).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul (Algebra.normUnits K x)))) =
      abelianizationRestrict V (Additive.ofMul ((localFormationHom K L iota τ :
        AbsoluteGaloisGroup K) : TopologicalAbelianization (AbsoluteGaloisGroup K))) := by
  let V' := V.comap (localFormationHom K L iota) (continuous_localFormationHom K L iota)
  have T := layerRestriction_localFormationMap K L iota V hV
  have hτs :
      localFormationHom K L iota τ ∈ ((ofOpenNormal V').localFormationMap K L iota).ground := by
    rw [← OpenSubgroup.mem_toSubgroup, localFormationMap_ofOpenNormal_ground_toSubgroup K L iota,
      ← range_localFormationHom]
    exact ⟨τ, rfl⟩
  have hτV' : τ ∈ (ofOpenNormal V').ground := by simp
  -- The steps below are written with `Eq.trans` and `congrArg`: rewriting in these goals is slow.
  -- In the layer `V ◁ G_K`, `N x` is the norm of `iota x` from the restricted layer
  -- `V ◁ Gal(Kˢ/iota(L))`, which corresponds to the layer `V' ◁ G_L` over `L`.
  have hNx : localGroundEquiv K V (Additive.ofMul (Algebra.normUnits K x)) =
      T.groundNorm (unitsFormation K)
        ((localFormationLayerEquiv K L iota (ofOpenNormal V')).groundEquiv
          (localGroundEquiv L V' (Additive.ofMul x))) :=
    (groundNorm_layerRestriction_localFormationMap K L iota V hV _).symm.trans
      (congrArg (T.groundNorm (unitsFormation K))
        (groundEquiv_localFormationLayerEquiv_localGroundEquiv K L iota V' _).symm)
  -- In the layer `V' ◁ G_L`, the finite Artin symbol of `x` is the class of `τ`.
  have hL : (localClassFormation L).arithmeticArtinMap (ofOpenNormal V')
        (localGroundEquiv L V' (Additive.ofMul x)) =
      Additive.ofMul (Abelianization.of
        ((⟨τ, hτV'⟩ : (ofOpenNormal V').ground) : (ofOpenNormal V').Gal)) :=
    (congrArg _ (groundEquivOfOpenNormal_unitsLevelEquiv L V' x).symm).trans
      (((localClassFormation L).abelianizationRestrict_absoluteArtinMap V' _).symm.trans
        ((congrArg _ hτ).trans (abelianizationRestrict_mk V' ⟨τ, hτV'⟩)))
  -- Pass to the layer `V ◁ G_K`, apply the Artin-Tate norm diagram to `hNx`, and compare the two
  -- local class formations to reach `hL`.
  refine ((localClassFormation K).abelianizationRestrict_absoluteArtinMap V _).trans ?_
  refine (congrArg ((localClassFormation K).arithmeticArtinMap (ofOpenNormal V))
    ((groundEquivOfOpenNormal_unitsLevelEquiv K V _).trans hNx)).trans ?_
  refine ((localClassFormation K).arithmeticArtinMap_groundNorm T _).trans ?_
  refine (congrArg T.inclusionHom ((arithmeticArtinMap_localFormationLayerEquiv K L iota _ _).trans
    (congrArg _ hL))).trans ?_
  exact localLayerInclusion_mk L iota V (ofOpenNormal V') T ⟨τ, hτV'⟩ hτs

/-- **Norm functoriality of the absolute local Artin map.** Let `L/K` be a finite extension of
nonarchimedean local fields, embedded in `Kˢ` by `iota`. If `τ ∈ Gal(AlgebraicClosure L/L)`
represents the absolute Artin symbol of `x ∈ Lˣ`, then its image under the embedding
`absoluteGaloisGroupExtend K L iota : G_L → G_K` represents the absolute Artin symbol of the norm
`N_{L/K} x`: in `G_K^ab`,

```text
Art_K (N_{L/K} x) = absoluteGaloisGroupExtend K L iota (Art_L x).
```
-/
theorem artinMap_norm (x : Lˣ) (τ : Field.absoluteGaloisGroup L)
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization L) = artinMap L x) :
    (absoluteGaloisGroupExtend K L iota τ : Field.absoluteGaloisGroupAbelianization K) =
      artinMap K (Algebra.normUnits K x) := by
  -- On the separable closures the absolute Artin symbol of `x` is the class of the restriction
  -- `τ'` of `τ`, and `absoluteGaloisGroupExtend` is `localFormationHom`.
  set τ' := absoluteGaloisGroupRestrictEquiv L τ
  have habs := (localClassFormation L).absoluteArtinMap_eq_of_mk_eq_fieldArtinMap x τ hτ
  -- It suffices to compare the two symbols in the quotients cut out by the open normal subgroups
  -- of `G_K` contained in `Gal(Kˢ/iota(L))`.
  -- Instance search does not find zero-dimensionality within its default budget here, so
  -- assemble it from the Krull topology being Hausdorff, compact and totally disconnected.
  have : T2Space (AbsoluteGaloisGroup K) := krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (galoisSubgroup K L iota).isOpen (one_mem _)
  have key : (localClassFormation K).absoluteArtinMap
      (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_toSubgroup_top_eq_fieldRange K)
        (Additive.ofMul (Algebra.normUnits K x))) =
      Additive.ofMul ((localFormationHom K L iota τ' : AbsoluteGaloisGroup K) :
        TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    eq_of_forall_le_abelianizationRestrict_eq N fun V hV ↦
      abelianizationRestrict_absoluteArtinMap_normUnits L iota V
        ((OpenNormalSubgroup.toSubgroup_le.mpr hV).trans hN) x τ' habs
  rw [artinMap_apply, key, toMul_ofMul, ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
  congr 1

end Norm

end TauCeti.ClassFieldTheory
