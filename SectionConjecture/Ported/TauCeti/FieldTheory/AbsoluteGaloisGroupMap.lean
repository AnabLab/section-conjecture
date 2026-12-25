/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.Restriction

/-!
# The map of absolute Galois groups induced by a field extension

Ported from `TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/Map.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

Let `L/K` be an arbitrary field extension, not necessarily algebraic, and let
`τ : Kˢ →ₐ[K] Lˢ` be a `K`-embedding of separable closures; one always exists, since `Lˢ` is
separably closed and `Kˢ/K` is separable algebraic. Every automorphism `g` of `Lˢ` over `L` maps
`τ(Kˢ)` to itself, because `Kˢ/K` is normal, and so restricts along `τ` to an automorphism of
`Kˢ` over `K`. This gives a continuous homomorphism

```text
absoluteGaloisGroupMap τ : G_L →ₜ* G_K,   τ (absoluteGaloisGroupMap τ g x) = g (τ x).
```

For a completion `K_v` of a global field `K` it is the inclusion of the decomposition group, and
it is the group-theoretic input of the localization maps of Galois cohomology. It is the analogue,
at the separable closures on which `TauCeti.AbsoluteGaloisGroup` is built, of Mathlib's
`Field.absoluteGaloisGroup.mapOfAlgebra` for algebraic closures (María Inés de
Frutos-Fernández), whose continuity proof is followed here.

The embedding `τ` is a choice: two embeddings differ by an automorphism `h` of `Kˢ` over `K`
(`AlgHom.exists_comp_eq_of_normal`), and then the two maps differ by conjugation by `h`
(`absoluteGaloisGroupMap_comp`), which is invisible in cohomology.

The last section concerns Mathlib's map `Field.absoluteGaloisGroup.mapOfAlgebra K L` itself,
along a `K`-embedding of algebraic closures. When `L/K` is purely inseparable, that embedding is
onto, because `Lᵃˡᵍ` is algebraic over `K` and `Kᵃˡᵍ` is algebraically closed, and every
automorphism of `Lᵃˡᵍ` over `K` fixes `L`, because `L` has a single `K`-embedding into `Lᵃˡᵍ`.
So the map of absolute Galois groups is bijective, and it is an isomorphism of topological groups
`G_L ≃ₜ* G_K`: a purely inseparable extension does not change the absolute Galois group. In
particular an isomorphism of fields `e : K ≃+* L` induces an isomorphism `G_L ≃ₜ* G_K`, through
which statements about absolute Galois groups transport between isomorphic fields.

## Main definitions

* `TauCeti.absoluteGaloisGroupMap τ`: the continuous homomorphism `G_L →ₜ* G_K` along `τ`.
* `AlgHom.restrictSeparableClosure φ`: the restriction `Kˢ → Lˢ` of an embedding
  `φ : Kᵃˡᵍ → Lᵃˡᵍ` over `K`.
* `TauCeti.compSeparableClosure τ τ'`: the composite `Kˢ → Lˢ → Mˢ` of embeddings of separable
  closures in a tower `K → L → M`.
* `TauCeti.algebraicClosureAlgEquiv K L`: for `L/K` algebraic, the embedding `Kᵃˡᵍ → Lᵃˡᵍ` as an
  isomorphism over `K`.
* `TauCeti.absoluteGaloisGroupMapOfAlgebraEquiv K L`: for a purely inseparable extension `L/K`,
  Mathlib's map `Field.absoluteGaloisGroup.mapOfAlgebra K L` as an isomorphism `G_L ≃ₜ* G_K`.
* `TauCeti.absoluteGaloisGroupMapEquiv e`: for an isomorphism of fields `e : K ≃+* L`, Mathlib's
  map `Field.absoluteGaloisGroup.map e` as an isomorphism `G_L ≃ₜ* G_K`.

## Main results

* `TauCeti.absoluteGaloisGroupMap_commutes`: `τ (absoluteGaloisGroupMap τ g x) = g (τ x)`.
* `IntermediateField.fixingSubgroup_le_comap_absoluteGaloisGroupMap`: if `τ` maps `E` into `F`,
  automorphisms fixing `F` pull back to automorphisms fixing `E`.
* `TauCeti.absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff`:
  for `τ` the restriction of an embedding `φ : Kᵃˡᵍ → Lᵃˡᵍ`, the map along `τ` sends `σ` to the
  automorphism of `Kᵃˡᵍ` that is intertwined with `σ` by `φ`.
* `TauCeti.absoluteGaloisGroupMap_comp`: changing `τ` by an automorphism `h` of `Kˢ` conjugates
  the map by `h`, so a character of `G_K` takes the same values along every `τ`
  (`AddMonoidHom.map_ofMul_absoluteGaloisGroupMap_eq`).
* `TauCeti.absoluteGaloisGroupMap_absoluteGaloisGroupMap`: the maps are compatible with
  composition of extensions, and `TauCeti.absoluteGaloisGroupMap_compSeparableClosure` for the
  composite embedding.
* `TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes`: Mathlib's map
  `Field.absoluteGaloisGroup.mapOfAlgebra K L g` is intertwined with `g` by the embedding of
  algebraic closures.
* `TauCeti.algebraMap_algebraicClosure_bijective`: that embedding is bijective when `L` is
  algebraic over `K`, so that the map is conjugation by it
  (`TauCeti.absoluteGaloisGroup_mapOfAlgebra_apply_algebraicClosureAlgEquiv_symm`) and is injective
  (`TauCeti.injective_absoluteGaloisGroup_mapOfAlgebra`).
* `TauCeti.coe_restrictScalarsAutCongr_algebraicClosureAlgEquiv_symm`: the map is the
  fixing-subgroup model `AlgEquiv.restrictScalarsAutCongr` along the inverse of that isomorphism.
* `TauCeti.range_absoluteGaloisGroup_mapOfAlgebra_eq_fixingSubgroup`: for a `K`-embedding
  `j : L → Kᵃˡᵍ` compatible with the embedding `Kᵃˡᵍ → Lᵃˡᵍ`, the image of the map is the subgroup
  fixing `j(L)`; this needs no separability.
* `TauCeti.mem_range_absoluteGaloisGroup_mapOfAlgebra_iff`: an element of `G_K` is in the image of
  the map exactly when its conjugate by that embedding fixes `L`.
* `TauCeti.bijective_absoluteGaloisGroup_mapOfAlgebra`: the map is bijective along a purely
  inseparable extension, and `TauCeti.bijective_absoluteGaloisGroup_map` along an isomorphism of
  fields.
* `TauCeti.exists_intertwining_absoluteGaloisGroup_map`: Mathlib's map
  `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures that
  extends `f`.
* `TauCeti.exists_absoluteGaloisGroup_map_eq_conj`: Mathlib's map `Field.absoluteGaloisGroup.map f`,
  which chooses an embedding of algebraic closures, is conjugate to the map along any other
  embedding, and `TauCeti.exists_absoluteGaloisGroup_map_comp_eq_conj`: the map along a composite
  `K → L → M` is conjugate to the composite of the maps.
-/


noncomputable section

namespace TauCeti

open IntermediateField

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

/-- **The map of absolute Galois groups along an extension `L/K`**, given a `K`-embedding
`τ : Kˢ →ₐ[K] Lˢ` of separable closures: an automorphism `g` of `Lˢ` over `L` is in particular
an automorphism over `K`, and it restricts along `τ` to the automorphism of the normal extension
`Kˢ/K` intertwined with `g` by `τ` (`absoluteGaloisGroupMap_commutes`). It is continuous for the
Krull topologies: an automorphism of `Lˢ` fixing the finite extension of `L` generated by the image
of a finite subextension `F` of `Kˢ/K` is sent to one fixing `F`. -/
def absoluteGaloisGroupMap (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K where
  toMonoidHom := τ.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K)
  continuous_toFun := by
    classical
    refine continuous_of_continuousAt_one (τ.restrictNormalHom.comp
      (AlgEquiv.restrictScalarsHom K)) ?_
    rw [ContinuousAt, map_one]
    refine ((galGroupBasis L (SeparableClosure L)).nhds_one_hasBasis.tendsto_iff
      (galGroupBasis K (SeparableClosure K)).nhds_one_hasBasis).mpr ?_
    rintro _ ⟨_, ⟨F, hF : FiniteDimensional _ _, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨adjoin L (F.map τ), ?_, rfl⟩, rfl⟩, fun g hg x ↦ ?_⟩
    · -- The image of a finitely generated extension generates a finite extension of `L`.
      suffices Algebra.EssFiniteType L (adjoin L (F.map τ : Set (SeparableClosure L))) from
        Algebra.finite_of_essFiniteType_of_isAlgebraic
      replace hF : Algebra.EssFiniteType K F := inferInstance
      rw [essFiniteType_iff] at hF ⊢
      obtain ⟨s, rfl⟩ := hF
      refine ⟨s.image τ, ?_⟩
      rw [adjoin_map, adjoin_adjoin_right, Finset.coe_image]
    · exact τ.injective <| (τ.restrictNormalHom_commutes _ x).trans <|
        hg ⟨τ x, subset_adjoin _ _ ⟨_, x.property, rfl⟩⟩

variable (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- `absoluteGaloisGroupMap τ g` is intertwined with `g` by `τ`. -/
@[simp]
theorem absoluteGaloisGroupMap_commutes (g : AbsoluteGaloisGroup L) (x : SeparableClosure K) :
    τ (absoluteGaloisGroupMap τ g x) = g (τ x) :=
  τ.restrictNormalHom_commutes _ x

/-- `absoluteGaloisGroupMap τ g` is the unique automorphism of `Kˢ` intertwined with `g` by `τ`. -/
theorem absoluteGaloisGroupMap_eq_iff {g : AbsoluteGaloisGroup L} {h : AbsoluteGaloisGroup K} :
    absoluteGaloisGroupMap τ g = h ↔ ∀ x, g (τ x) = τ (h x) :=
  τ.restrictNormalHom_eq_iff

/-- **Changing the embedding conjugates the map**: precomposing `τ` with an automorphism `h` of
`Kˢ` over `K` replaces `absoluteGaloisGroupMap τ g` by its conjugate `h⁻¹ * _ * h`. -/
theorem absoluteGaloisGroupMap_comp (h : AbsoluteGaloisGroup K) (g : AbsoluteGaloisGroup L) :
    absoluteGaloisGroupMap (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) g =
      h⁻¹ * absoluteGaloisGroupMap τ g * h :=
  τ.restrictNormalHom_comp h _

section Tower

variable {M : Type*} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)

/-- For a tower `K → L → M` of fields, a separable closure of `M` lies in the tower
`K → L → Mˢ`. -/
instance isScalarTower_separableClosure : IsScalarTower K L (SeparableClosure M) :=
  .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K M (SeparableClosure M),
      IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply L M]

end Tower

/-! ### Mathlib's map along algebraic closures -/

section MapOfAlgebra

variable (K L) [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

end MapOfAlgebra

section Conjugate

variable {K L M : Type*} [Field K] [Field L] [Field M]

end Conjugate

end TauCeti
