/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.FieldTheory.AbsoluteGaloisGroupMap
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.Restriction
import SectionConjecture.Ported.TauCeti.ContCohomology.CarryCocycle
import TauCeti.RepresentationTheory.Homological.ContCohomology.ComparisonDegreeTwo
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.RelBrCocycle
import SectionConjecture.Ported.TauCeti.Brauer.Splitting

/-!
# Base change of Brauer classes along an arbitrary field extension

Ported from `TauCeti/NumberTheory/ClassFieldTheory/Brauer/BaseChange.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

For an arbitrary field extension `L/K`, not necessarily algebraic, this file defines the
**base change** of cohomological Brauer classes

`brBaseChange K L : Br K →+ Br L`.

Choose a `K`-embedding `τ : Kˢ →ₐ[K] Lˢ` of separable closures. It induces the compatible pair
made of the continuous homomorphism `TauCeti.absoluteGaloisGroupMap τ : G_L → G_K` and the map
`(Kˢ)ˣ → (Lˢ)ˣ` of units, `unitsCoeffBaseChange τ`, and `brBaseChange K L` is the pullback along
this pair on the explicit model `H²(Gal(Kˢ/K), (Kˢ)ˣ)` of `Br K` (`unitsRepH2Equiv`). For the
completion `K_v` of a number field it is the localization map `Br K → Br K_v`, restriction to the
decomposition group, which is how the local invariants of a global Brauer class are defined.

The map does not depend on `τ` (`brBaseChange_apply` holds for every `τ`): two embeddings differ
by an automorphism `h` of `Kˢ`, which changes the compatible pair by the inner automorphism of
`h`, and inner automorphisms act trivially on cohomology
(`TauCeti.ContCohomology.explicitMap2_eq_self_of_inner`). Consequently base change is functorial
(`brBaseChange_self`, `brBaseChange_brBaseChange`), and for an extension embedded in `Kˢ` it is
the restriction `brRes` of `TauCeti.NumberTheory.ClassFieldTheory.Brauer.Restriction`, whichever
embedding is used there (`brBaseChange_eq_brRes`).

On central simple algebras, base change is `A ↦ A ⊗_K L`; that comparison is not made here.

## Main definitions

* `TauCeti.ClassFieldTheory.unitsCoeffBaseChange τ`: the map `(Kˢ)ˣ → (Lˢ)ˣ` along `τ`.
* `TauCeti.ClassFieldTheory.brBaseChange K L`: base change `Br K →+ Br L`.

## Main results

* `TauCeti.ClassFieldTheory.explicitMap2_absoluteGaloisGroupMap_eq`: a pullback on `H²` along
  the decomposition map of an embedding `τ` of separable closures and a coefficient map that
  depends on `τ` compatibly with the Galois action does not depend on `τ`.
* `TauCeti.ClassFieldTheory.brBaseChange_apply`: base change is the pullback along the compatible
  pair of any embedding `τ` of separable closures.
* `TauCeti.ClassFieldTheory.brBaseChange_self`,
  `TauCeti.ClassFieldTheory.brBaseChange_brBaseChange`: functoriality in the extension.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_brRes`: for an extension embedded in `Kˢ`, base
  change is restriction.
* `TauCeti.ClassFieldTheory.brBaseChange_eq_zero_of_algHom`: a class split by `L` is split by
  every extension of `L`.
* `TauCeti.ClassFieldTheory.brBaseChange_relBrInfl`: base change of a class inflated from a finite
  normal layer `L/K` is inflated from any finite normal layer `M/F` receiving `L`, along restriction
  `Gal(M/F) → Gal(L/K)` and the inclusion `Lˣ → Mˣ`.
* `TauCeti.ClassFieldTheory.brBaseChange_characterCarryCocycle`: base change of the carry class
  `a ∪ δχ` of a character `χ` of `G_K` and `a ∈ Kˣ` is the carry class of `χ` read on `G_L` and
  the image of `a` in `Lˣ`.
* `TauCeti.ClassFieldTheory.mem_range_relBrInfl_iff_brBaseChange_eq_zero`: the classes inflated
  from a finite normal layer `L/K` are exactly those whose base change to `L` vanishes.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5,
  and Chapter VIII, §1, for the localization maps of Galois cohomology.
* J.-P. Serre, *Local Fields*, Chapter X, §4.
-/


noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

universe u v w

/-- **Inner automorphisms act trivially on explicit `H²`.** For `g : G`, pullback along the
compatible pair of the inner automorphism `x ↦ g⁻¹ * x * g` and the action of `g` on the
coefficients is the identity of `H²(G, M)`. Copied from the upstream
`TauCeti/RepresentationTheory/Homological/ContCohomology/ComparisonDegreeTwo.lean`, which the pinned
version of that file lacks. -/
private theorem explicitMap2_eq_self_of_inner (G M : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] (g : G) (φ : G →ₜ* G)
    (hφ : ∀ x, φ x = g⁻¹ * x * g)
    (f : M →+ M) (hf : ∀ m, f m = g • m) (hfc : Continuous f)
    (hequiv : ∀ (h : G) (m : M), f (φ h • m) = h • f m) (x : H2 G M) :
    explicitMap2 G M G M φ f hfc hequiv x = x := by
  have hF (m : M) : (ofDiscreteModulePair (φ : G →* G) f.toIntLinearMap
      fun h m ↦ hequiv h m).hom m = (ofDiscreteModule ℤ G M).ρ g m :=
    (ofDiscreteModulePair_hom_apply (φ : G →* G) f.toIntLinearMap (fun h m ↦ hequiv h m) m).trans
      ((hf m).trans (ofDiscreteModule_ρ_apply_apply g m).symm)
  apply (explicitH2AddEquivContinuousCohomology G M).injective
  rw [← explicitH2AddEquivContinuousCohomology_map G M G M φ f hequiv x,
    TauCeti.ContinuousCohomology.map_eq_id_of_inner g φ hφ _ hF
      (ofDiscreteModule_isSmoothDiscrete ℤ G M) 2]
  rfl

/-! ### The coefficient map -/

section Coefficients

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- **The units of `Kˢ` as units of `Lˢ`** along an embedding `τ : Kˢ →ₐ[K] Lˢ`: the coefficient
leg of base change of Brauer classes. -/
def unitsCoeffBaseChange : UnitsCoeff K →+ UnitsCoeff L :=
  MonoidHom.toAdditive (Units.map (τ : SeparableClosure K →* SeparableClosure L))

/-- `unitsCoeffBaseChange τ` applies `τ` to a unit. -/
@[simp]
theorem toMul_unitsCoeffBaseChange (x : UnitsCoeff K) :
    (unitsCoeffBaseChange τ x).toMul =
      Units.map (τ : SeparableClosure K →* SeparableClosure L) x.toMul :=
  (rfl)

/-- **`unitsCoeffBaseChange τ` is equivariant** along `absoluteGaloisGroupMap τ : G_L → G_K`. -/
theorem unitsCoeffBaseChange_smul (g : AbsoluteGaloisGroup L) (x : UnitsCoeff K) :
    unitsCoeffBaseChange τ (absoluteGaloisGroupMap τ g • x) = g • unitsCoeffBaseChange τ x := by
  refine Additive.toMul.injective (Units.ext ?_)
  simp only [toMul_unitsCoeffBaseChange, Additive.toMul_smul, AlgEquiv.smul_units_def,
    Units.coe_map, MonoidHom.coe_coe, absoluteGaloisGroupMap_commutes]

/-- Changing the embedding `τ` by an automorphism `h` of `Kˢ` precomposes the coefficient map with
the action of `h`. -/
theorem unitsCoeffBaseChange_comp (h : AbsoluteGaloisGroup K) (x : UnitsCoeff K) :
    unitsCoeffBaseChange (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) x =
      unitsCoeffBaseChange τ (h • x) := by
  refine Additive.toMul.injective (Units.ext ?_)
  simp only [toMul_unitsCoeffBaseChange, Additive.toMul_smul, AlgEquiv.smul_units_def,
    Units.coe_map, MonoidHom.coe_coe, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

end Coefficients

/-! ### Base change of Brauer classes -/

variable (K : Type u) [Field K] (L : Type v) [Field L] [Algebra K L]

/-- **Pullbacks along embeddings of separable closures do not depend on the embedding.** Let
`M` be a discrete `G_K`-module, `N` a discrete `G_L`-module, and `F τ : M → N` a coefficient map
for every `K`-embedding `τ : Kˢ →ₐ[K] Lˢ`, equivariant along `absoluteGaloisGroupMap τ`, such
that changing `τ` by an automorphism `h` of `Kˢ` precomposes `F τ` with the action of `h`. Then
the pullback on the explicit `H²` along `(absoluteGaloisGroupMap τ, F τ)` is the same for every
`τ`: a second embedding is `τ ∘ h`, and the pair of `τ ∘ h` is that of `τ` after the inner pair
of `h`, which acts trivially on cohomology. -/
theorem explicitMap2_absoluteGaloisGroupMap_eq
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {N : Type v} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup L) N] [ContinuousSMul (AbsoluteGaloisGroup L) N]
    (F : (SeparableClosure K →ₐ[K] SeparableClosure L) → M →+ N)
    (hF : ∀ τ (g : AbsoluteGaloisGroup L) (m : M), F τ (absoluteGaloisGroupMap τ g • m) = g • F τ m)
    (hFcomp : ∀ τ (h : AbsoluteGaloisGroup K) (m : M),
      F (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) m = F τ (h • m))
    (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L) :
    explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N (absoluteGaloisGroupMap τ)
        (F τ) continuous_of_discreteTopology (hF τ) =
      explicitMap2 (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N
        (absoluteGaloisGroupMap τ') (F τ') continuous_of_discreteTopology (hF τ') := by
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  -- The inner compatible pair of `h` on `H²(G_K, M)`.
  let c : AbsoluteGaloisGroup K →ₜ* AbsoluteGaloisGroup K :=
    { toMonoidHom := (MulAut.conj h⁻¹).toMonoidHom
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hc (x : AbsoluteGaloisGroup K) : c x = h⁻¹ * x * h := by simp [c]
  let f := DistribSMul.toAddMonoidHom M h
  have hf (x : AbsoluteGaloisGroup K) (m : M) : f (c x • m) = x • f m := by
    simp only [f, DistribSMul.toAddMonoidHom_apply, hc, smul_smul]
    congr 1
    group
  -- The pair of `τ ∘ h` is the pair of `τ` after the inner pair of `h`.
  have hgrp : absoluteGaloisGroupMap (τ.comp h) = c.comp (absoluteGaloisGroupMap τ) :=
    ContinuousMonoidHom.ext fun g ↦ by
      rw [ContinuousMonoidHom.comp_toFun, hc, absoluteGaloisGroupMap_comp]
  have hcoeff : F (τ.comp h) = (F τ).comp f := AddMonoidHom.ext fun m ↦ hFcomp τ h m
  have hψ : ∀ (g : AbsoluteGaloisGroup L) (m : M),
      (F τ).comp f (c.comp (absoluteGaloisGroupMap τ) g • m) = g • (F τ).comp f m :=
    fun g m ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ContinuousMonoidHom.comp_toFun, hf,
        hF]
  have hpair := explicitMap2_congr_of_eq (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup L) N _ _ _ _
    (hf := continuous_of_discreteTopology) (hq := continuous_of_discreteTopology)
    (hφ := hF (τ.comp h)) (hψ := hψ) hgrp hcoeff
  rw [hpair, explicitMap2_comp (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup K) M c f
    continuous_of_discreteTopology hf (AbsoluteGaloisGroup L) N (absoluteGaloisGroupMap τ) (F τ)
    continuous_of_discreteTopology (hF τ)]
  refine AddMonoidHom.ext fun x ↦ ?_
  rw [AddMonoidHom.comp_apply, explicitMap2_eq_self_of_inner _ _ h c hc f (fun _ ↦ rfl)]

/-- **Base change of Brauer classes** `Br K → Br L` along an arbitrary field extension `L/K`: the
pullback along the absolute Galois groups `G_L → G_K` and the units `(Kˢ)ˣ → (Lˢ)ˣ` induced by an
embedding of separable closures `Kˢ → Lˢ`. It does not depend on the embedding
(`brBaseChange_apply`). For a completion `K_v` of a number field `K` it is the localization map
`Br K → Br K_v`. -/
def brBaseChange : Br K →+ Br L :=
  ((unitsRepH2Equiv L : H2 (AbsoluteGaloisGroup L) (UnitsCoeff L) →+ Br L).comp
    (explicitMap2 (AbsoluteGaloisGroup K) (UnitsCoeff K) (AbsoluteGaloisGroup L) (UnitsCoeff L)
      (absoluteGaloisGroupMap IsSepClosed.lift) (unitsCoeffBaseChange IsSepClosed.lift)
      continuous_of_discreteTopology (unitsCoeffBaseChange_smul IsSepClosed.lift))).comp
    ((unitsRepH2Equiv K).symm : Br K →+ H2 (AbsoluteGaloisGroup K) (UnitsCoeff K))

/-- **Base change is the pullback along any embedding of separable closures**: for every
`K`-embedding `τ : Kˢ →ₐ[K] Lˢ`, `brBaseChange K L` is the pullback along `G_L → G_K` and
`(Kˢ)ˣ → (Lˢ)ˣ` induced by `τ`, read on the explicit models of `Br K` and `Br L`. -/
theorem brBaseChange_apply (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (x : Br K) :
    brBaseChange K L x =
      unitsRepH2Equiv L (explicitMap2 (AbsoluteGaloisGroup K) (UnitsCoeff K)
        (AbsoluteGaloisGroup L) (UnitsCoeff L) (absoluteGaloisGroupMap τ)
        (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
        ((unitsRepH2Equiv K).symm x)) := by
  rw [brBaseChange, explicitMap2_absoluteGaloisGroupMap_eq K L (fun τ ↦ unitsCoeffBaseChange τ)
    unitsCoeffBaseChange_smul unitsCoeffBaseChange_comp IsSepClosed.lift τ]
  rfl

/-- **Base change along an embedded extension is restriction**: if `L/K` is embedded in `Kˢ` by
`σ`, then `brBaseChange K L` is the restriction `brRes K L σ`. In particular `brRes K L σ` does
not depend on `σ`. -/
theorem brBaseChange_eq_brRes (σ : L →ₐ[K] SeparableClosure K) :
    brBaseChange K L = brRes K L σ := by
  -- Base change along the inverse of the identification `Lˢ ≃ Kˢ` extending `σ`.
  let ψ : SeparableClosure K →ₐ[K] SeparableClosure L :=
    (AlgEquiv.ofRingEquiv (f := (separableClosureRingEquiv K L σ).symm)
      (separableClosureRingEquiv_symm_algebraMap_base K L σ) :
        SeparableClosure K →ₐ[K] SeparableClosure L)
  refine AddMonoidHom.ext fun x ↦ ?_
  have hpair := explicitMap2_congr_of_eq (AbsoluteGaloisGroup K) (UnitsCoeff K)
    (AbsoluteGaloisGroup L) (UnitsCoeff L) (absoluteGaloisGroupMap ψ)
    ((ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup).comp
      (absoluteGaloisGroupEquivFixingSubgroup K L σ))
    (unitsCoeffBaseChange ψ) (unitsCoeffMap K L σ)
    (hf := continuous_of_discreteTopology) (hq := continuous_of_discreteTopology)
    (hφ := unitsCoeffBaseChange_smul ψ) (hψ := fun g m ↦ unitsCoeffMap_smul K L σ g m)
    (ContinuousMonoidHom.ext fun g ↦ (absoluteGaloisGroupMap_eq_iff ψ).2 fun y ↦ by simp [ψ])
    (AddMonoidHom.ext fun _ ↦ Additive.toMul.injective (Units.ext (by simp [ψ])))
  rw [brBaseChange_apply K L ψ, brRes_eq_explicitMap2, hpair]

/-! ### Base change of carry classes -/

/-! ### Base change of inflated classes -/

section Relative

variable (K : Type) [Field K] (F : Type) [Field F] [Algebra K F]
  (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [Normal K L]
  (M : Type) [Field M] [Algebra F M] [FiniteDimensional F M] [Normal F M]
  [Algebra K M] [IsScalarTower K F M] [Algebra L M] [IsScalarTower K L M]
  (σ : L →ₐ[K] SeparableClosure K) (σ' : M →ₐ[F] SeparableClosure F)

/-- The values of a `2`-cocycle pushed along `unitsBaseChangeHom K E L M` are the images in `Mˣ`
of its values at the restrictions to `E`. Copied from the upstream
`TauCeti/FieldTheory/GaloisCohomology/Inflation.lean`, which the pinned version of that file
lacks. -/
private theorem toMul_mapCocycles₂_unitsBaseChangeHom {K E L M : Type} [Field K] [Field E]
    [Algebra K E] [Normal K E] [Field L] [Field M] [Algebra K L] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [Algebra E M] [IsScalarTower K E M]
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(E/K) Eˣ)) (g h : Gal(M/L)) :
    Additive.toMul (Rep.toAdditive ((groupCohomology.mapCocycles₂
        ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K E L M) c) (g, h))) =
      Units.map (algebraMap E M : E →* M) (Additive.toMul (Rep.toAdditive
        (c ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K) g,
          (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K) h)))) :=
  (rfl)

/-- **Base change of an inflated Brauer class.** Let `L/K` be finite normal, embedded in `Kˢ`
by `σ`, let `F/K` be any extension and `M/F` finite normal, embedded in `Fˢ` by `σ'`, with a
compatible `K`-embedding `L → M`. Then base change to `F` of the class inflated from
`y ∈ H²(Gal(L/K), Lˣ)` is the class inflated from the image of `y` in `H²(Gal(M/F), Mˣ)`, along
restriction `Gal(M/F) → Gal(L/K)` and the inclusion `Lˣ → Mˣ`. -/
theorem brBaseChange_relBrInfl (y : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2) :
    brBaseChange K F (relBrInfl K L σ y) =
      relBrInfl F M σ' (groupCohomology.map
        ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K L F M) 2 y) := by
  -- An embedding `τ : Kˢ → Fˢ` with `τ ∘ σ = σ' ∘ (L → M)`, extending the embedding
  -- `σ' ∘ (L → M)` of `σ(L)` to the separable extension `Kˢ/σ(L)`.
  obtain ⟨τ, hτ⟩ : ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure F,
      ∀ x : L, τ (σ x) = σ' (algebraMap L M x) := by
    obtain ⟨τ, hτ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K := K) σ.fieldRange
      (E := SeparableClosure K) (M := SeparableClosure F)
      (((σ'.restrictScalars K).comp (IsScalarTower.toAlgHom K L M)).comp
        (σ.equivFieldRange.symm : σ.fieldRange →ₐ[K] L))
    refine ⟨τ, fun x ↦ ?_⟩
    have := congrArg (fun g : σ.fieldRange →ₐ[K] SeparableClosure F ↦ g (σ.equivFieldRange x)) hτ
    simpa [AlgHom.domRestrict] using this
  -- Restricting `g ∈ G_F` to `M` and then to `L` is restricting its image in `G_K` to `L`.
  have hres (g : AbsoluteGaloisGroup F) : σ.restrictNormalHom (absoluteGaloisGroupMap τ g) =
      (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
        (σ'.restrictNormalHom g) := by
    refine σ.restrictNormalHom_eq_iff.2 fun x ↦ τ.injective ?_
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, absoluteGaloisGroupMap_commutes, hτ, hτ,
      ← AlgHom.restrictNormalHom_commutes]
    congr 1
    exact (AlgEquiv.restrictNormal_commutes ((σ'.restrictNormalHom g).restrictScalars K) L x).symm
  induction y using groupCohomology.H2_induction_on with
  | h c =>
  rw [groupCohomology.H2π_comp_map_apply, relBrInfl_H2π, relBrInfl_H2π, brBaseChange_apply K F τ,
    AddEquiv.symm_apply_apply, explicitMap2_mk]
  congr 2
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨g, h⟩ := p
  refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g h).trans ?_
  refine Additive.toMul.injective (Units.ext ?_)
  rw [toMul_unitsCoeffBaseChange, relBrCocycle_apply, relBrCocycle_apply, hres, hres]
  simp only [embeddedUnitsEquivInvariants_apply, toMul_coe_embeddedUnitsInvariants]
  rw [toMul_mapCocycles₂_unitsBaseChangeHom]
  -- Both sides are `σ' (algebraMap L M u)` for the same unit `u` of `L`, by the choice of `τ`.
  exact hτ _

end Relative

/-! ### The relative Brauer group as a kernel -/

section Kernel

variable (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  [Normal K L] (σ : L →ₐ[K] SeparableClosure K)

end Kernel

end TauCeti.ClassFieldTheory
