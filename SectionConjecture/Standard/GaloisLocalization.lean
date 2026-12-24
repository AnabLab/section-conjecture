import SectionConjecture.PartI.HermiteMinkowski
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-!
# Decomposition maps and localization in Galois cohomology

Let `K` be a field with algebraic closure `K̄`, and let `k` be a field extension of `K`, for
instance the completion `K_v` of a number field at a place `v`. An embedding `ι : K̄ → k̄` over `K`
of `K̄` into an algebraic closure of `k` gives the *decomposition map*
`decompHom ι : G_k → Gal(K̄/K)`, sending a local automorphism `σ` to the unique `τ` with
`ι ∘ τ = σ ∘ ι` (`decompHom_spec`). It is a continuous homomorphism for the Krull topologies. Its
image is the decomposition group of the place of `K̄` cut out by `ι`, and a different choice of `ι`
conjugates it.

Restriction along the decomposition map is the *localization map* of the draft (`\loc_v`,
`splitglobal.tex` l.473, l.520, l.562):

* `loc ι M n : Hⁿ(Gal(K̄/K), M) ⟶ Hⁿ(G_k, M)` for a topological representation `M` of
  `Gal(K̄/K)`;
* `locS ι S M n : Hⁿ(G_{K,S}, M) ⟶ Hⁿ(G_k, M)` for a topological representation `M` of the group
  `G_{K,S} = PartI.GalS K K̄ S` of #548. It factors as inflation to `Gal(K̄/K)` followed by `loc`
  (`locS_eq`).

Cohomology is Mathlib's `continuousCohomology`, and both maps are instances of
`ContinuousCohomology.map`, so its functoriality applies to them. This is item A10 (#577) of the
list in #557, first part; the local Kummer map comes later.

Searched Mathlib, TauCeti and openai/math for a restriction map from a local to a global absolute
Galois group. openai/math has `SAV.Lift.res` (`ShaAV/Statement/Galois.lean`), a plain
homomorphism between the groups `Gal(AlgebraicClosure _/_)`, together with its continuity, and the
project wraps it as `PartI.localGaloisRestriction`. TauCeti's `decompositionHom`
(`NumberTheory/NumberField/LocalGlobal/DecompositionGroup.lean`) is for finite Galois extensions
only. Neither has the source `Field.absoluteGaloisGroup k` of the local cohomology statements
(`Standard/LocalGaloisCohomology.lean`) and the target `Gal(K̄/K)` of `GalS`, so the map is
constructed here, by the argument of Mathlib's `Field.absoluteGaloisGroup.mapOfAlgebra`.
-/

universe u

namespace SectionConjecture.Standard

open CategoryTheory IntermediateField PartI

noncomputable section

variable {K Kb k : Type u} [Field K] [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  [Field k] [Algebra K k]

/-- **The decomposition map** `G_k → Gal(K̄/K)` of an embedding `ι : K̄ → k̄` over `K`. It sends
`σ` to the unique `τ` with `ι ∘ τ = σ ∘ ι` (`decompHom_spec`); `ι(K̄)` is stable under `σ` because
`K̄/K` is normal. -/
def decompHom (ι : Kb →ₐ[K] AlgebraicClosure k) : Field.absoluteGaloisGroup k →ₜ* Gal(Kb/K) :=
  letI : Algebra Kb (AlgebraicClosure k) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower K Kb (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  haveI : Normal K Kb := IsAlgClosure.normal K Kb
  letI F : Field.absoluteGaloisGroup k →* Gal(Kb/K) :=
    (AlgEquiv.restrictNormalHom Kb).comp (AlgEquiv.restrictScalarsHom K)
  { __ := F
    continuous_toFun := by
      classical
      apply continuous_of_continuousAt_one F
      rw [ContinuousAt, map_one]
      refine ((galGroupBasis k (AlgebraicClosure k)).nhds_one_hasBasis.tendsto_iff
        (galGroupBasis K Kb).nhds_one_hasBasis).mpr ?_
      rintro _ ⟨_, ⟨E, hE : FiniteDimensional _ _, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨adjoin k (E.map ι), ?_, rfl⟩, rfl⟩, fun σ hσ x ↦ ?_⟩
      · suffices Algebra.EssFiniteType k (adjoin k (E.map ι : Set (AlgebraicClosure k))) by
          apply Algebra.finite_of_essFiniteType_of_isAlgebraic
        replace hE : Algebra.EssFiniteType K E := inferInstance
        rw [essFiniteType_iff] at hE ⊢
        obtain ⟨s, rfl⟩ := hE
        use s.image ι
        rw [adjoin_map, adjoin_adjoin_right, Finset.coe_image]
      · exact ι.injective <| ((σ.restrictScalarsHom K).restrictNormal_commutes Kb x).trans <|
          hσ ⟨ι x, subset_adjoin _ _ ⟨_, x.2, rfl⟩⟩ }

/-- The decomposition map intertwines `ι`: `ι (τ x) = σ (ι x)` for `τ = decompHom ι σ`. -/
theorem decompHom_spec (ι : Kb →ₐ[K] AlgebraicClosure k) (σ : Field.absoluteGaloisGroup k)
    (x : Kb) :
    ι (decompHom ι σ x) = DFunLike.coe (F := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) σ (ι x) :=
  letI : Algebra Kb (AlgebraicClosure k) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower K Kb (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  haveI : Normal K Kb := IsAlgClosure.normal K Kb
  (AlgEquiv.restrictScalarsHom K σ).restrictNormal_commutes Kb x

/-- The decomposition map is determined by `decompHom_spec`. -/
theorem decompHom_eq_iff (ι : Kb →ₐ[K] AlgebraicClosure k) (σ : Field.absoluteGaloisGroup k)
    (τ : Gal(Kb/K)) :
    decompHom ι σ = τ ↔
      ∀ x, ι (τ x) = DFunLike.coe (F := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) σ (ι x) :=
  ⟨fun h x ↦ h ▸ decompHom_spec ι σ x,
    fun h ↦ AlgEquiv.ext fun x ↦ ι.injective <| (decompHom_spec ι σ x).trans (h x).symm⟩

/-- The quotient map `Gal(K̄/K) → G_{K,S}`. -/
def galSMk (S : Set ℕ) : Gal(Kb/K) →ₜ* GalS K Kb S where
  __ := QuotientGroup.mk' (ramKernel K Kb S)
  continuous_toFun := continuous_quot_mk

/-- The decomposition map `G_k → G_{K,S}` of `ι`. -/
def decompHomS (ι : Kb →ₐ[K] AlgebraicClosure k) (S : Set ℕ) :
    Field.absoluteGaloisGroup k →ₜ* GalS K Kb S :=
  (galSMk S).comp (decompHom ι)

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- **The localization map** `Hⁿ(Gal(K̄/K), M) ⟶ Hⁿ(G_k, M)`, restriction along the
decomposition map of `ι` (`\loc_v` in the draft). -/
abbrev loc (ι : Kb →ₐ[K] AlgebraicClosure k) (M : TopRep R Gal(Kb/K)) (n : ℕ) :
    continuousCohomology n M ⟶
      continuousCohomology n (TopRep.res (decompHom ι : Field.absoluteGaloisGroup k →* _) M) :=
  ContinuousCohomology.map (decompHom ι) (𝟙 _) n

/-- **The localization map** `Hⁿ(G_{K,S}, M) ⟶ Hⁿ(G_k, M)`, restriction along the decomposition
map of `ι` into `G_{K,S}`. -/
abbrev locS (ι : Kb →ₐ[K] AlgebraicClosure k) (S : Set ℕ) (M : TopRep R (GalS K Kb S))
    (n : ℕ) :
    continuousCohomology n M ⟶
      continuousCohomology n (TopRep.res (decompHomS ι S : Field.absoluteGaloisGroup k →* _) M) :=
  ContinuousCohomology.map (decompHomS ι S) (𝟙 _) n

/-- Localization from `G_{K,S}` is inflation to `Gal(K̄/K)` followed by localization. -/
theorem locS_eq (ι : Kb →ₐ[K] AlgebraicClosure k) (S : Set ℕ) (M : TopRep R (GalS K Kb S))
    (n : ℕ) :
    locS ι S M n = ContinuousCohomology.map (galSMk S) (𝟙 _) n ≫ loc ι _ n := by
  rw [← ContinuousCohomology.map_comp]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end

end SectionConjecture.Standard
