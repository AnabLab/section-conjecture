import SectionConjecture.Standard.SIdeles
import SectionConjecture.Standard.SIdelesDivisible
import SectionConjecture.Standard.CartierDualEvaluation
import SectionConjecture.Standard.ClassFormation
import SectionConjecture.Standard.PoitouTateSequence
import SectionConjecture.Standard.CycloLevels
import SectionConjecture.Standard.IdeleClassFormation.CoinducedFamily
import SectionConjecture.Standard.IdeleClassFormation.IdeleFunctions
import SectionConjecture.Standard.GlobalEulerProduct
import SectionConjecture.Standard.ExtInternalHom
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic

/-!
# The class formation of `S`-idèle classes and the local terms of Poitou–Tate duality

Let `K` be a number field, `K̄` an algebraic closure, `S` a finite set of rational primes and
`G_S = G_{K,S}` (`PartI.GalS`), with the discrete `G_S`-modules `E_S → J_S → C_S` of
`Standard/SIdeles.lean`. For each prime `p ∈ S`, let `L_{p,i}` (`i ∈ I p`) be the completions of
`K` at the places above `p`, with `K`-embeddings `ι p i : K̄ → L̄_{p,i}`. This file states pieces B
and C of the plan on issue #1768 for Poitou–Tate duality:
* `exists_isPClassFormation_ideleClassesS` (B-exist): `(G_S, C_S)` is a `p`-class formation for
  every `p ∈ S`, and its global invariant is the sum of the local invariants;
* `bijective_alphaMap_one_ideleClassesS` (B-rec): for such a class formation,
  `α¹(U, ℤ/p^m)` is bijective;
* `exists_ext_dual_ideles_equiv` (C): `Ext^r_{G_S}(M^D, E_S) ≃ H^r(G_S, M)`,
  `Ext^r_{G_S}(M^D, J_S) ≃ ∏_v H^r(K_v, M)` (`r = 1, 2`, and `0` for `r ≥ 3`), compatibly with
  localization and with the local cup products.

The local terms are TauCeti's Brauer group `Br L = H²(G_L, (Lˢ)ˣ)` (`TauCeti.ClassFieldTheory.Br`),
the place maps `J_S → (L̄_{p,i})ˣ` (`idelePlaceHom`) and `μ_n(K_S) → (L̄_{p,i})ˣ`
(`rootsPlaceHom`), and the maps they induce on `H²` (`resPlace`, `kummerPlace`).

The local invariants appear only through injective maps `Br L → ℚ/ℤ`, and the sum formula is
stated for classes of odd order, for which the real places contribute nothing; this is the form in
which Poitou–Tate duality for modules of odd order uses them.
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian Limits PartI TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.ContinuousCohomology
open scoped TensorProduct

section SepClosure

variable (L : Type) [Field L] [CharZero L]

/-- In characteristic zero, TauCeti's separable closure `Lˢ`, a subfield of `AlgebraicClosure L`,
is all of `AlgebraicClosure L`. -/
noncomputable def sepClosureEquivAlgClosure : SeparableClosure L ≃ₐ[L] AlgebraicClosure L :=
  (IntermediateField.equivOfEq (Iff.mpr (separableClosure.eq_top_iff (F := L)
    (E := AlgebraicClosure L)) inferInstance)).trans
    IntermediateField.topEquiv

theorem coe_sepClosureEquivAlgClosure (x : SeparableClosure L) :
    sepClosureEquivAlgClosure L x = (x : AlgebraicClosure L) :=
  rfl

/-- `σ ∈ G_L` acts on `Lˢ` as on `AlgebraicClosure L`. -/
theorem sepClosureEquivAlgClosure_symm_apply_smul (σ : Gal(AlgebraicClosure L/L))
    (x : AlgebraicClosure L) :
    (sepClosureEquivAlgClosure L).symm (σ x) =
      absoluteGaloisGroupRestrictEquiv L σ • (sepClosureEquivAlgClosure L).symm x := by
  apply (sepClosureEquivAlgClosure L).injective
  rw [AlgEquiv.apply_symm_apply, coe_sepClosureEquivAlgClosure, AlgEquiv.smul_def,
    coe_absoluteGaloisGroupRestrictEquiv_apply, ← coe_sepClosureEquivAlgClosure,
    AlgEquiv.apply_symm_apply]

end SepClosure

/-- The decomposition subgroup of `G_S` at the place specified by `ι`. -/
noncomputable abbrev decompGroupS {K Kb L : Type} [Field K] [Field Kb] [Algebra K Kb]
    [IsAlgClosure K Kb] [Field L] [Algebra K L] (ι : Kb →ₐ[K] AlgebraicClosure L) (S : Set ℕ) :
    Subgroup (GalS K Kb S) :=
  (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).range

/-- The surjection of the absolute local Galois group onto its image in `G_S`. -/
noncomputable def toDecompGroupS {K Kb L : Type} [Field K] [Field Kb] [Algebra K Kb]
    [IsAlgClosure K Kb] [Field L] [Algebra K L] (ι : Kb →ₐ[K] AlgebraicClosure L) (S : Set ℕ) :
    Field.absoluteGaloisGroup L →ₜ* decompGroupS ι S where
  __ := (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).rangeRestrict
  continuous_toFun := (decompHomS ι S).continuous.subtype_mk _

section PlaceMaps

variable (K : Type) [Field K] (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  [CharZero Kb] (S : Finset ℕ)

local instance : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime' {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

local instance (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction Gal(Kb/K) A] [ContinuousSMul Gal(Kb/K) A] :
    ContinuousSMul (GalS K Kb S) (FixedPoints.addSubgroup (ramKernel K Kb S) A) :=
  continuousSMul_quotient_fixedPoints_addSubgroup _ _

variable (p : S.filter Nat.Prime) (L : Type) [Field L] [CharZero L] [Algebra K L]
  [Algebra ℚ_[p] L]

/-- The map `K̄ ⊗_ℚ ℚ_p → L̄`, `a ⊗ b ↦ ι(a) b`, given by a `K`-embedding `ι : K̄ → L̄`. -/
noncomputable def tensorPlace (ι : Kb →ₐ[K] AlgebraicClosure L) :
    Kb ⊗[ℚ] ℚ_[p] →ₐ[ℚ] AlgebraicClosure L :=
  Algebra.TensorProduct.lift ι.toRingHom.toRatAlgHom
    (algebraMap ℚ_[p] (AlgebraicClosure L)).toRatAlgHom fun _ _ ↦ Commute.all _ _

theorem tensorPlace_tensorGal (ι : Kb →ₐ[K] AlgebraicClosure L) (σ : Gal(AlgebraicClosure L/L))
    (y : Kb ⊗[ℚ] ℚ_[p]) :
    tensorPlace K Kb S p L ι (tensorGal K ℚ_[p] (decompHom ι σ) y) =
      σ (tensorPlace K Kb S p L ι y) := by
  induction y with
  | add y z hy hz =>
    simp only [_root_.map_add, hy, hz]
  | tmul a b =>
    rw [tensorGal_tmul]
    simp only [tensorPlace, Algebra.TensorProduct.lift_tmul, RingHom.toRatAlgHom_apply]
    change ι _ * _ = σ (ι a * _)
    rw [map_mul]
    refine congrArg₂ (· * ·) (decompHom_spec ι σ a) ?_
    rw [IsScalarTower.algebraMap_apply ℚ_[p] L (AlgebraicClosure L), AlgEquiv.commutes]

/-- The `p`-component of an `S`-adèle of `K̄`, sent to `L̄` by `tensorPlace`. -/
noncomputable def sAdelePlace (ι : Kb →ₐ[K] AlgebraicClosure L) :
    SAdeleRing Kb S →+* AlgebraicClosure L :=
  (tensorPlace K Kb S p L ι).toRingHom.comp
    ((Pi.evalRingHom (fun q : S.filter Nat.Prime ↦ Kb ⊗[ℚ] ℚ_[q]) p).comp
      (RingHom.fst _ (Kb ⊗[ℚ] ℝ)))

/-- The place map `J_{K̄,S} → (Lˢ)ˣ` on units of `S`-adèles, written additively. -/
noncomputable def idelePlace (ι : Kb →ₐ[K] AlgebraicClosure L) : IdeleCoeff Kb S →+ UnitsCoeff L :=
  MonoidHom.toAdditive (Units.map
    ((sepClosureEquivAlgClosure L).symm.toRingEquiv.toRingHom.comp
      (sAdelePlace K Kb S p L ι)).toMonoidHom)

theorem idelePlace_smul (ι : Kb →ₐ[K] AlgebraicClosure L) (σ : Field.absoluteGaloisGroup L)
    (x : IdeleCoeff Kb S) :
    idelePlace K Kb S p L ι (decompHom ι σ • x) =
      absoluteGaloisGroupRestrictEquiv L σ • idelePlace K Kb S p L ι x := by
  apply Additive.toMul.injective
  apply Units.ext
  exact (congrArg (sepClosureEquivAlgClosure L).symm
    (tensorPlace_tensorGal K Kb S p L ι σ _)).trans
    (sepClosureEquivAlgClosure_symm_apply_smul L σ _)

theorem idelePlace_decompHomS_smul (ι : Kb →ₐ[K] AlgebraicClosure L)
    (σ : Field.absoluteGaloisGroup L)
    (x : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)) :
    idelePlace K Kb S p L ι (decompHomS ι (S : Set ℕ) σ • x : FixedPoints.addSubgroup _ _) =
      absoluteGaloisGroupRestrictEquiv L σ • idelePlace K Kb S p L ι x :=
  idelePlace_smul K Kb S p L ι σ x

/-- **The place map** `J_S → (L̄)ˣ` at the place of `K` given by `ι`, as a morphism of
coefficient objects for `G_L` along the decomposition map `G_L → G_S` (`decompHomS`). -/
noncomputable def idelePlaceHom (ι : Kb →ₐ[K] AlgebraicClosure L) :
    TopRep.res (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)
      (ofDiscreteModule ℤ (GalS K Kb S)
        (FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S))) ⟶ unitsRep L :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨((idelePlace K Kb S p L ι).comp (AddSubgroup.subtype _)).toIntLinearMap,
          continuous_of_discreteTopology⟩
      isIntertwining' σ := by
        ext x
        exact idelePlace_decompHomS_smul K Kb S p L ι σ x }

/-- The place map `μ_n(K̄) → (Lˢ)ˣ` given by `ι`, written additively. -/
noncomputable def rootsPlace (n : ℕ) (ι : Kb →ₐ[K] AlgebraicClosure L) :
    RootsCoeff Kb n →+ UnitsCoeff L :=
  MonoidHom.toAdditive ((Units.map
    ((sepClosureEquivAlgClosure L).symm.toRingEquiv.toRingHom.comp
      ι.toRingHom).toMonoidHom).comp (rootsOfUnity n Kb).subtype)

omit [CharZero Kb] in
theorem rootsPlace_smul (n : ℕ) (ι : Kb →ₐ[K] AlgebraicClosure L)
    (σ : Field.absoluteGaloisGroup L) (x : RootsCoeff Kb n) :
    rootsPlace K Kb L n ι (decompHom ι σ • x) =
      absoluteGaloisGroupRestrictEquiv L σ • rootsPlace K Kb L n ι x := by
  apply Additive.toMul.injective
  apply Units.ext
  exact (congrArg (sepClosureEquivAlgClosure L).symm (decompHom_spec ι σ _)).trans
    (sepClosureEquivAlgClosure_symm_apply_smul L σ _)

omit [CharZero Kb] in
theorem rootsPlace_decompHomS_smul (n : ℕ) (ι : Kb →ₐ[K] AlgebraicClosure L)
    (σ : Field.absoluteGaloisGroup L)
    (x : FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)) :
    rootsPlace K Kb L n ι (decompHomS ι (S : Set ℕ) σ • x : FixedPoints.addSubgroup _ _) =
      absoluteGaloisGroupRestrictEquiv L σ • rootsPlace K Kb L n ι x :=
  rootsPlace_smul K Kb L n ι σ x

/-- **The Kummer place map** `μ_n(K_S) → (L̄)ˣ` at the place of `K` given by `ι`, as a morphism
of coefficient objects for `G_L` along `decompHomS`. -/
noncomputable def rootsPlaceHom (n : ℕ) (ι : Kb →ₐ[K] AlgebraicClosure L) :
    TopRep.res (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)
      (ofDiscreteModule ℤ (GalS K Kb S)
        (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n))) ⟶ unitsRep L :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨((rootsPlace K Kb L n ι).comp (AddSubgroup.subtype _)).toIntLinearMap,
          continuous_of_discreteTopology⟩
      isIntertwining' σ := by
        ext x
        exact rootsPlace_decompHomS_smul K Kb S L n ι σ x }

/-- **The local component** `H²(G_S, J_S) → Br L` at the place of `K` given by `ι`: restriction
along `G_L → G_S` followed by the place map `idelePlaceHom`. -/
noncomputable def resPlace (ι : Kb →ₐ[K] AlgebraicClosure L) :
    continuousCohomology 2 (ofDiscreteModule ℤ (GalS K Kb S)
      (FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S))) →+ Br L :=
  (_root_.ContinuousCohomology.map (decompHomS ι (S : Set ℕ)) (idelePlaceHom K Kb S p L ι) 2).hom

/-- **The local Kummer map** `H²(K_v, μ_n) → Br L` at the place of `K` given by `ι`, induced by
`rootsPlaceHom`. -/
noncomputable def kummerPlace (n : ℕ) (ι : Kb →ₐ[K] AlgebraicClosure L) :
    continuousCohomology 2 (TopRep.res
      (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)
      (ofDiscreteModule ℤ (GalS K Kb S)
        (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)))) →+ Br L :=
  (coeffMap (rootsPlaceHom K Kb S L n ι) 2).hom

end PlaceMaps

section KummerInjective

/-! ### The local Kummer maps are injective

`kummerPlace : H²(L, μ_n(K_S)) → Br L` is injective when every prime factor of `n` lies in `S`
(`injective_kummerPlace`). In that case `K_S` contains `μ_n(K̄)`
(`fixedPoints_ramKernel_rootsOfUnity_eq_top`), so `ι` identifies `μ_n(K_S)` with `μ_n(L̄)` as
`G_L`-modules (`bijective_rootsPlaceMu`), and `H²(L, μ_n) → Br L` is injective by Hilbert 90
(`coeffMap_muToUnits_injective`). -/

variable (K : Type) [Field K] (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  [CharZero Kb] (S : Finset ℕ) (L : Type) [Field L] [CharZero L] [Algebra K L]

/-- The place map `μ_n(K_S) → μ_n(L̄)` given by a `K`-embedding `ι : K̄ → L̄`, written
additively. -/
noncomputable def rootsPlaceMu (n : ℕ) (ι : Kb →ₐ[K] AlgebraicClosure L) :
    FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n) →+ MuCoeff L n :=
  (MonoidHom.toAdditive (restrictRootsOfUnity ι n)).comp (AddSubgroup.subtype _)

omit [IsAlgClosure K Kb] [CharZero Kb] [CharZero L] in
theorem coe_rootsPlaceMu (n : ℕ) (ι : Kb →ₐ[K] AlgebraicClosure L)
    (x : FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)) :
    (((Additive.toMul (rootsPlaceMu K Kb S L n ι x) : rootsOfUnity n (AlgebraicClosure L)) :
      (AlgebraicClosure L)ˣ) : AlgebraicClosure L) =
      ι (((Additive.toMul (x : RootsCoeff Kb n) : rootsOfUnity n Kb) : Kbˣ) : Kb) :=
  restrictRootsOfUnity_coe_apply ι _

/-- **The place map** `μ_n(K_S) → μ_n(L̄)` given by `ι`, as a morphism of coefficient objects for
`G_L` along `decompHomS`. -/
noncomputable def rootsPlaceMuHom (n : ℕ) (ι : Kb →ₐ[K] AlgebraicClosure L) :
    TopRep.res (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)
      (ofDiscreteModule ℤ (GalS K Kb S)
        (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n))) ⟶ muRep L n :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨(rootsPlaceMu K Kb S L n ι).toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' σ := by
        ext x
        exact (coe_rootsPlaceMu K Kb S L n ι _).trans
          ((decompHom_spec ι σ _).trans
            (muRep_ρ_apply (n := n) σ (rootsPlaceMu K Kb S L n ι x)).symm) }

omit [CharZero Kb] in
/-- `rootsPlaceHom` is `rootsPlaceMuHom` followed by the inclusion `μ_n(L̄) ⊆ (Lˢ)ˣ`. -/
theorem rootsPlaceHom_eq_comp (n : ℕ) [NeZero (n : L)] (ι : Kb →ₐ[K] AlgebraicClosure L) :
    rootsPlaceHom K Kb S L n ι = rootsPlaceMuHom K Kb S L n ι ≫ muToUnits L n := by
  ext x
  apply Additive.toMul.injective
  apply Units.ext
  exact (sepClosureEquivAlgClosure L).injective ((AlgEquiv.apply_symm_apply _ _).trans rfl)

/-- If every prime factor of `n` lies in `S`, the place map `μ_n(K_S) → μ_n(L̄)` is bijective: `K_S`
contains `μ_n(K̄)`, and both groups have `n` elements. -/
theorem bijective_rootsPlaceMu {n : ℕ} (hn : n ≠ 0) (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S)
    (ι : Kb →ₐ[K] AlgebraicClosure L) : Function.Bijective (rootsPlaceMu K Kb S L n ι) := by
  have hinj : Function.Injective (rootsPlaceMu K Kb S L n ι) := by
    intro x y h
    have h' := congrArg (fun z : MuCoeff L n ↦ (((Additive.toMul z : rootsOfUnity n
      (AlgebraicClosure L)) : (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) h
    simp only [coe_rootsPlaceMu] at h'
    exact Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.ext (ι.injective h'))))
  have : NeZero n := ⟨hn⟩
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have : NeZero (n : Kb) := ⟨Nat.cast_ne_zero.2 hn⟩
  refine hinj.bijective_of_nat_card_le ?_
  have htop := fixedPoints_ramKernel_rootsOfUnity_eq_top K Kb (S : Set ℕ) hn hS
  calc Nat.card (MuCoeff L n) = Nat.card (rootsOfUnity n (AlgebraicClosure L)) := rfl
    _ ≤ n := card_rootsOfUnity _ _
    _ = Nat.card (rootsOfUnity n Kb) := (HasEnoughRootsOfUnity.natCard_rootsOfUnity Kb n).symm
    _ = Nat.card (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)) := by
      rw [htop, AddSubgroup.card_top]
      rfl

/-- **The local Kummer maps are injective.** Let `n ≠ 0` have all its prime factors in `S`, `L` a
field of characteristic zero containing `K`, and `ι : K̄ → L̄` a `K`-embedding. Then the map
`H²(L, μ_n(K_S)) → Br L` induced by `ι` (`kummerPlace`) is injective. Since `K_S` contains
`μ_n(K̄)`, the place map identifies `μ_n(K_S)` with `μ_n(L̄)` as `G_L`-modules, and the map
`H²(L, μ_n) → Br L` is injective by Hilbert 90 (`coeffMap_muToUnits_injective`). -/
theorem injective_kummerPlace {n : ℕ} (hn : n ≠ 0) (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S)
    (ι : Kb →ₐ[K] AlgebraicClosure L) : Function.Injective (kummerPlace K Kb S L n ι) := by
  have : NeZero (n : L) := ⟨Nat.cast_ne_zero.2 hn⟩
  let e := AddEquiv.ofBijective (rootsPlaceMu K Kb S L n ι)
    (bijective_rootsPlaceMu K Kb S L hn hS ι)
  let g : muRep L n ⟶ TopRep.res
      (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)
      (ofDiscreteModule ℤ (GalS K Kb S)
        (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n))) :=
    TopRep.ofHom
      { toContinuousLinearMap :=
          ⟨e.symm.toAddMonoidHom.toIntLinearMap, continuous_of_discreteTopology⟩
        isIntertwining' σ := by
          refine ContinuousLinearMap.ext fun y ↦ e.injective ?_
          refine (e.apply_symm_apply _).trans ?_
          refine Eq.trans ?_ (TopRep.hom_comm_apply (rootsPlaceMuHom K Kb S L n ι) σ
            (e.symm y)).symm
          exact congrArg _ (e.apply_symm_apply y).symm }
  have hfg : rootsPlaceMuHom K Kb S L n ι ≫ g = 𝟙 _ := by
    ext x
    exact e.symm_apply_apply x
  have key (z) : kummerPlace K Kb S L n ι z = ContinuousCohomology.coeffMap (muToUnits L n) 2
      (ContinuousCohomology.coeffMap (rootsPlaceMuHom K Kb S L n ι) 2 z) := by
    simp only [kummerPlace, rootsPlaceHom_eq_comp, ContinuousCohomology.coeffMap_comp]
    rfl
  have hleft (z) : ContinuousCohomology.coeffMap g 2
      (ContinuousCohomology.coeffMap (rootsPlaceMuHom K Kb S L n ι) 2 z) = z := by
    rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp, hfg,
      ContinuousCohomology.coeffMap_id]
    rfl
  intro x y hxy
  rw [key, key] at hxy
  rw [← hleft x, ← hleft y, coeffMap_muToUnits_injective L n hxy]

/-! ### Localization of the internal hom

Evaluation at a place followed by Cartier biduality gives the comparison map
`cartierIdeleLoc` of Milne, *Arithmetic Duality Theorems*, Chapter I, Lemma 4.13.
Its compatibility with the diagonal and with cup products uses only the defining
property of evaluation. The Shapiro comparison is needed for bijectivity.
-/

/-- Naturality of the cup product when both pairings map into a common target. -/
private theorem cup_map_eq_coeffMap_cup {R : Type} [CommRing R] [TopologicalSpace R]
    {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y Z : TopRep R G} {X' Y' Z' W : TopRep R H} (P : TopPairing X Y Z)
    (Q : TopPairing X' Y' Z') (φ : H →ₜ* G)
    (f : TopRep.res (φ : H →* G) X ⟶ X') (g : TopRep.res (φ : H →* G) Y ⟶ Y')
    (h : TopRep.res (φ : H →* G) Z ⟶ W) (k : Z' ⟶ W)
    (hc : ∀ (x : X.V) (y : Y.V), h (P.bil x y) = k (Q.bil (f x) (g y))) (r s : ℕ)
    (a : continuousCohomology r X) (b : continuousCohomology s Y) :
    _root_.ContinuousCohomology.map φ h (r + s) (P.cup r s a b) =
      coeffMap k (r + s) (Q.cup r s (_root_.ContinuousCohomology.map φ f r a)
        (_root_.ContinuousCohomology.map φ g s b)) := by
  let T : TopPairing X' Y' W :=
    { bil := Q.bil.compr₂ k.hom.toLinearMap
      cont := k.hom.continuous.comp Q.cont
      equivariant := fun σ x y ↦ (congrArg k.hom (Q.equivariant σ x y)).trans
        (TopRep.hom_comm_apply k σ _) }
  refine (P.cup_map T φ f g h hc r s a b).trans ?_
  have he := Q.cup_coeffMap T (𝟙 _) (𝟙 _) k (fun x y ↦ rfl) r s
    (_root_.ContinuousCohomology.map φ f r a) (_root_.ContinuousCohomology.map φ g s b)
  rw [coeffMap_id, coeffMap_id] at he
  exact he.symm

section PlaceEvaluation

set_option hygiene false in
local notation "μS[" n "]" =>
  FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)

/-- The place map takes the global roots of unity onto the `n`-torsion of the local units. -/
theorem rootsPlace_range (ι : Kb →ₐ[K] AlgebraicClosure L) {n : ℕ} (hn : n ≠ 0)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) (u : UnitsCoeff L) (hu : n • u = 0) :
    ∃ x : μS[n], rootsPlace K Kb L n ι x.val = u := by
  let v := Units.map (sepClosureEquivAlgClosure L).toRingEquiv.toRingHom.toMonoidHom u.toMul
  have hv : v ∈ rootsOfUnity n (AlgebraicClosure L) := by
    rw [mem_rootsOfUnity]
    unfold v
    rw [← map_pow, show u.toMul ^ n = 1 from congrArg Additive.toMul hu, map_one]
  obtain ⟨x, hx⟩ := (bijective_rootsPlaceMu K Kb S L hn hS ι).surjective
    (Additive.ofMul (⟨v, hv⟩ : rootsOfUnity n (AlgebraicClosure L)))
  refine ⟨x, Additive.toMul.injective (Units.ext ?_)⟩
  change (sepClosureEquivAlgClosure L).symm (ι ((x.val.toMul.val : Kbˣ) : Kb)) = u.toMul.val
  rw [← coe_rootsPlaceMu K Kb S L n ι x, hx]
  exact (sepClosureEquivAlgClosure L).symm_apply_apply _

variable (M : Type) [AddCommGroup M] [DistribMulAction (GalS K Kb S) M] [Finite M]

set_option hygiene false in
local notation "MD" => InternalHom (GalS K Kb S) M μS[Nat.card M]

/-- Evaluating a character at a point and applying the place map gives every local
units-valued character of the Cartier dual exactly once. -/
noncomputable def cartierEvalPlace (ι : Kb →ₐ[K] AlgebraicClosure L)
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) :
    M ≃+ (MD →+ UnitsCoeff L) := by
  let n := Nat.card M
  have hn : n ≠ 0 := Nat.card_pos.ne'
  let f : μS[n] →+ UnitsCoeff L := (rootsPlace K Kb L n ι).comp (AddSubgroup.subtype _)
  have hi : Function.Injective f := by
    intro x y h
    have hxy := congrArg (fun u : UnitsCoeff L ↦ u.toMul.val) h
    exact Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.ext
      (ι.injective ((sepClosureEquivAlgClosure L).symm.injective hxy)))))
  have hpost := AddMonoidHom.compHom_bijective_of_forall_nsmul_eq_zero (M := MD) hi
    (InternalHom.nsmul_eq_zero_of_domain (n := n) fun _ ↦ card_nsmul_eq_zero')
    (rootsPlace_range K Kb S L ι hn hS)
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  let e : μS[n] ≃+ RootsCoeff Kb n := by
    rw [fixedPoints_ramKernel_rootsOfUnity_eq_top K Kb (S : Set ℕ) hn hS]
    exact AddSubgroup.topEquiv
  have hbid := bijective_cartierBidual (G := GalS K Kb S) (M := M) e fun _ ↦ card_nsmul_eq_zero'
  have hev : Function.Bijective ((InternalHom.evalPairing (GalS K Kb S) (M := M)
      (N := ↥μS[n])).flip) :=
    ⟨fun _ _ h ↦ hbid.injective (InternalHom.ext h), fun ψ ↦ by
      obtain ⟨x, hx⟩ := hbid.surjective (InternalHom.of _ ψ)
      exact ⟨x, congrArg InternalHom.toAddMonoidHom hx⟩⟩
  exact AddEquiv.ofBijective ((AddMonoidHom.compHom f).comp
    (InternalHom.evalPairing (GalS K Kb S)).flip) (hpost.comp hev)

local instance {S : Finset ℕ} (p : S.filter Nat.Prime) : Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

set_option hygiene false in
local notation "JS" => FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)

variable (p : S.filter Nat.Prime) [Algebra ℚ_[p] L] (ι : Kb →ₐ[K] AlgebraicClosure L)
  (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)

/-- The map `Hom(M^D, J_S) → M` at a place, obtained by evaluating the idèle there. -/
noncomputable def cartierIdelePlace :
    InternalHom (GalS K Kb S) MD JS →+ M :=
  (cartierEvalPlace K Kb S L M ι hS).symm.toAddMonoidHom.comp
    ((AddMonoidHom.compHom ((idelePlace K Kb S p L ι).comp (AddSubgroup.subtype _))).comp
      (InternalHom.evalPairing (GalS K Kb S)))

/-- Evaluation commutes with the place map. -/
theorem cartierIdelePlace_spec (f : InternalHom (GalS K Kb S) MD JS) (φ : MD) :
    rootsPlace K Kb L (Nat.card M) ι
      (φ.toAddMonoidHom (cartierIdelePlace K Kb S L M p ι hS f)).val =
    idelePlace K Kb S p L ι (f.toAddMonoidHom φ).val :=
  DFunLike.congr_fun ((cartierEvalPlace K Kb S L M ι hS).apply_symm_apply
    (((idelePlace K Kb S p L ι).comp (AddSubgroup.subtype _)).comp f.toAddMonoidHom)) φ

/-- The coefficient map at a place is equivariant along the decomposition map. -/
theorem cartierIdelePlace_smul (σ : Field.absoluteGaloisGroup L)
    (f : InternalHom (GalS K Kb S) MD JS) :
    cartierIdelePlace K Kb S L M p ι hS (decompHomS ι (S : Set ℕ) σ • f) =
      decompHomS ι (S : Set ℕ) σ • cartierIdelePlace K Kb S L M p ι hS f := by
  apply (cartierEvalPlace K Kb S L M ι hS).injective
  let g := decompHomS ι (S : Set ℕ) σ
  refine AddMonoidHom.ext fun φ ↦ ?_
  obtain ⟨ψ, rfl⟩ := MulAction.surjective g φ
  refine (cartierIdelePlace_spec K Kb S L M p ι hS (g • f) (g • ψ)).trans ?_
  have hf : (g • f).toAddMonoidHom (g • ψ) = g • f.toAddMonoidHom ψ :=
    InternalHom.evalPairing_equivariant g f ψ
  have hψ (x : M) : (g • ψ).toAddMonoidHom (g • x) = g • ψ.toAddMonoidHom x :=
    InternalHom.evalPairing_equivariant g ψ x
  change _ = rootsPlace K Kb L (Nat.card M) ι
    ((g • ψ).toAddMonoidHom (g • cartierIdelePlace K Kb S L M p ι hS f)).val
  rw [hf, hψ]
  exact (idelePlace_decompHomS_smul K Kb S p L ι σ _).trans
    ((congrArg (absoluteGaloisGroupRestrictEquiv L σ • ·)
      (cartierIdelePlace_spec K Kb S L M p ι hS f ψ).symm).trans
        (rootsPlace_decompHomS_smul K Kb S L (Nat.card M) ι σ _).symm)

/-- The place map composed with the diagonal at the level of coefficients. -/
theorem cartierIdelePlace_diagonal (m : M) :
    cartierIdelePlace K Kb S L M p ι hS
      (InternalHom.postcomp _ (fixedPointsMap (sUnitsToIdeles Kb S K))
        (cartierEvalUnits K Kb S M (n := Nat.card M) Nat.card_pos.ne' m)) = m := by
  apply (cartierEvalPlace K Kb S L M ι hS).injective
  refine AddMonoidHom.ext fun φ ↦ ?_
  refine (cartierIdelePlace_spec K Kb S L M p ι hS _ φ).trans ?_
  apply Additive.toMul.injective
  apply Units.ext
  let a : Kb := ((φ.toAddMonoidHom m).val.toMul.val : Kbˣ)
  change (sepClosureEquivAlgClosure L).symm (tensorPlace K Kb S p L ι (a ⊗ₜ[ℚ] 1)) =
    (sepClosureEquivAlgClosure L).symm (ι a)
  simp [tensorPlace]

variable [TopologicalSpace M] [DiscreteTopology M]

set_option hygiene false in
local notation "RES[" X "]" => TopRep.res
  (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)
  (ofDiscreteModule ℤ (GalS K Kb S) X)

/-- Evaluation at the place as a morphism of coefficient objects over the local group. -/
noncomputable def cartierIdelePlaceHom :
    RES[InternalHom (GalS K Kb S) MD JS] ⟶ RES[M] :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨(cartierIdelePlace K Kb S L M p ι hS).toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' σ := by
        ext x
        exact cartierIdelePlace_smul K Kb S L M p ι hS σ x }

set_option hygiene false in
local notation "HG[" n ", " X "]" =>
  continuousCohomology n (ofDiscreteModule ℤ (GalS K Kb S) X)

/-- Restriction to a place followed by evaluation on the Cartier dual. -/
noncomputable def cartierIdeleLoc (r : ℕ) :
    HG[r, InternalHom (GalS K Kb S) MD JS] →+ continuousCohomology r RES[M] :=
  (_root_.ContinuousCohomology.map (decompHomS ι (S : Set ℕ))
    (cartierIdelePlaceHom K Kb S L M p ι hS) r).hom

set_option hygiene false in
local notation "DRES[" X "]" => TopRep.res (decompGroupS ι (S : Set ℕ)).subtype
  (ofDiscreteModule ℤ (GalS K Kb S) X)

/-- The place map intertwines the action of the decomposition subgroup. -/
noncomputable def cartierIdeleDecompHom :
    DRES[InternalHom (GalS K Kb S) MD JS] ⟶ DRES[M] :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨(cartierIdelePlace K Kb S L M p ι hS).toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' g := by
        obtain ⟨g, σ, rfl⟩ := g
        ext x
        exact cartierIdelePlace_smul K Kb S L M p ι hS σ x }

/-- Restrict to the decomposition subgroup and evaluate the idèle there. -/
noncomputable def cartierIdeleDecomp (r : ℕ) :
    HG[r, InternalHom (GalS K Kb S) MD JS] →+ continuousCohomology r DRES[M] :=
  (_root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype
    (decompGroupS ι (S : Set ℕ))) (cartierIdeleDecompHom K Kb S L M p ι hS) r).hom

/-- Inflation from the decomposition subgroup to the absolute local Galois group. -/
noncomputable def decompInflation (r : ℕ) :
    continuousCohomology r DRES[M] →+ continuousCohomology r RES[M] :=
  (_root_.ContinuousCohomology.map (X := DRES[M]) (Y := RES[M])
    (toDecompGroupS ι (S : Set ℕ)) (𝟙 _) r).hom

/-- Localization is the decomposition group map followed by local inflation. -/
theorem cartierIdeleLoc_eq_inflation (r : ℕ)
    (y : HG[r, InternalHom (GalS K Kb S) MD JS]) :
    cartierIdeleLoc K Kb S L M p ι hS r y =
      decompInflation K Kb S L M ι r (cartierIdeleDecomp K Kb S L M p ι hS r y) := by
  exact ConcreteCategory.congr_hom (_root_.ContinuousCohomology.map_comp (Z := RES[M])
    (ContinuousMonoidHom.subgroupSubtype (decompGroupS ι (S : Set ℕ)))
    (toDecompGroupS ι (S : Set ℕ)) (cartierIdeleDecompHom K Kb S L M p ι hS) (𝟙 _) r) y

/-- Localization commutes with the diagonal inclusion of the global units. -/
theorem cartierIdeleLoc_diagonal (r : ℕ)
    (y : HG[r, InternalHom (GalS K Kb S) MD
      (FixedPoints.addSubgroup (ramKernel K Kb S) (SUnitCoeff Kb S))]) :
    cartierIdeleLoc K Kb S L M p ι hS r
      ((coeffMap (internalHomPostcomp MD (fixedPointsMap (sUnitsToIdeles Kb S K))) r).hom y) =
      (locS ι (S : Set ℕ) (ofDiscreteModule ℤ (GalS K Kb S) M) r).hom
        (cartierUnitsCohomologyEquiv K Kb S M hS r y) := by
  let e := cartierEvalUnitsIso K Kb S M hS
  let d := internalHomPostcomp MD (fixedPointsMap (N := ramKernel K Kb S)
    (sUnitsToIdeles Kb S K))
  let f := cartierIdelePlaceHom K Kb S L M p ι hS
  let φ := decompHomS ι (S : Set ℕ)
  have he : (TopRep.resFunctor (φ : Field.absoluteGaloisGroup L →* GalS K Kb S)).map
      (e.hom ≫ d) ≫ f = 𝟙 _ ≫ 𝟙 _ := by
    ext m
    exact cartierIdelePlace_diagonal K Kb S L M p ι hS m
  have h := map_comp_coeffMap (X := ofDiscreteModule ℤ (GalS K Kb S) M) φ (𝟙 _)
    f (e.hom ≫ d) (𝟙 _) he r
  rw [coeffMap_id, Category.comp_id, coeffMap_comp, Category.assoc] at h
  let z := cartierUnitsCohomologyEquiv K Kb S M hS r y
  have hy : (coeffMap e.hom r).hom z = y :=
    (cartierUnitsCohomologyEquiv K Kb S M hS r).symm_apply_apply _
  have hx := congrArg (fun g ↦ TopModuleCat.Hom.hom g z) h
  rw [ConcreteCategory.comp_apply, hy] at hx
  exact hx.symm

/-- The two local evaluations intertwine the cup products, in arbitrary degrees. -/
theorem cartierIdeleLoc_cup (r s : ℕ)
    (y : HG[r, InternalHom (GalS K Kb S) MD JS]) (z : HG[s, MD]) :
    _root_.ContinuousCohomology.map (decompHomS ι (S : Set ℕ)) (idelePlaceHom K Kb S p L ι)
      (r + s) ((evalTopPairing MD JS).flip.cup r s y z) =
    coeffMap (rootsPlaceHom K Kb S L (Nat.card M) ι) (r + s)
      (((cartierPairing K Kb (S : Set ℕ) M).res
        (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)).cup r s
          (cartierIdeleLoc K Kb S L M p ι hS r y)
          ((locS ι (S : Set ℕ) (ofDiscreteModule ℤ (GalS K Kb S) MD) s).hom z)) :=
  cup_map_eq_coeffMap_cup (evalTopPairing MD JS).flip
    ((cartierPairing K Kb (S : Set ℕ) M).res
      (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S))
    (decompHomS ι (S : Set ℕ)) (cartierIdelePlaceHom K Kb S L M p ι hS) (𝟙 _)
    (idelePlaceHom K Kb S p L ι) (rootsPlaceHom K Kb S L (Nat.card M) ι)
    (fun x y ↦ (cartierIdelePlace_spec K Kb S L M p ι hS x y).symm) r s y z

end PlaceEvaluation

end KummerInjective

section SUnitRoots

variable {Kb : Type} [Field Kb] {S : Finset ℕ} {n : ℕ}

/-- Clearing denominators by the same power of the primes in `S` works for an `n`-th root. -/
private theorem sUnits_of_pow (hn : 0 < n) {u : Kbˣ} (hu : u ^ n ∈ sUnits Kb S) :
    u ∈ sUnits Kb S := by
  obtain ⟨k, h, h'⟩ := hu
  let a := (∏ p ∈ S.filter Nat.Prime, (p : Kb)) ^ k
  have ha : IsIntegral ℤ a := (IsIntegral.prod _ fun p _ ↦ isIntegral_natCast p).pow k
  have aux (z : Kb) (hz : IsIntegral ℤ (a * z ^ n)) : IsIntegral ℤ (a * z) := by
    apply IsIntegral.of_pow hn
    rw [mul_pow, show a ^ n = a ^ (n - 1) * a by
      rw [← pow_succ, Nat.sub_add_cancel hn], mul_assoc]
    exact (ha.pow _).mul hz
  refine ⟨k, aux _ ?_, aux _ ?_⟩
  · rwa [← Units.val_pow_eq_pow_val]
  · rwa [← Units.val_pow_eq_pow_val, inv_pow]

/-- An `S`-unit is a unit in every valuation ring of residue characteristic outside `S`. -/
private theorem sUnits_isUnit (W : ValuationSubring Kb)
    (hW : ringChar (IsLocalRing.ResidueField W) ∉ S) (u : sUnits Kb S) :
    ∃ z : W, (z : Kb) = (u : Kbˣ) ∧ IsUnit z := by
  obtain ⟨k, h, h'⟩ := u.2
  let N : ℕ := ∏ p ∈ S.filter Nat.Prime, p
  have hN : IsUnit ((N : W) ^ k) := by
    apply IsUnit.pow
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    unfold N
    rw [Nat.cast_prod]
    refine Finset.prod_ne_zero_iff.mpr fun p hp hzero ↦ hW ?_
    obtain ⟨hpS, hpp⟩ := Finset.mem_filter.mp hp
    rwa [CharP.ringChar_of_prime_eq_zero hpp hzero]
  obtain ⟨b, hb⟩ := hN.exists_left_inv
  have mem (x : Kb) (hx : IsIntegral ℤ ((∏ p ∈ S.filter Nat.Prime, (p : Kb)) ^ k * x)) :
      x ∈ W := by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := W))
    have he : algebraMap W Kb (b * y) = x := by
      rw [map_mul, hy, ← mul_assoc, ← Nat.cast_prod]
      have hbk := congrArg (algebraMap W Kb) hb
      rw [map_mul, map_pow, map_natCast, map_one] at hbk
      exact (congrArg (· * x) hbk).trans (one_mul _)
    exact he ▸ (b * y).property
  exact ⟨⟨_, mem _ h⟩, rfl, IsUnit.of_mul_eq_one ⟨_, mem _ h'⟩
    (Subtype.ext (Units.mul_inv (u : Kbˣ)))⟩

/-- Inertia fixes an `S`-unit if it fixes its `n`-th power and `n` is supported on `S`. -/
private theorem inertia_fix_sUnit {K : Type} [Field K] [Algebra K Kb] (hn : n ≠ 0)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) {σ : Gal(Kb/K)} (hσ : σ ∈ inertiaOutside K Kb S)
    (y : SUnitCoeff Kb S) (h : σ • (n • y) = n • y) : σ • y = y := by
  obtain ⟨W, hW, τ, hτ, rfl⟩ := hσ
  have hnW : (n : IsLocalRing.ResidueField W) ≠ 0 := by
    intro he
    have hdvd := (ringChar.spec _ n).mp he
    rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField W)
        (ringChar (IsLocalRing.ResidueField W)) with hp | hp
    · exact hW (hS _ hp hdvd)
    · rw [hp] at hdvd
      exact hn (Nat.eq_zero_of_zero_dvd hdvd)
  let u := (Additive.toMul y : sUnits Kb S)
  obtain ⟨z, hz, hu⟩ := sUnits_isUnit W hW u
  have hpow : (τ • z) ^ n = z ^ n := by
    have he := congrArg (fun a : SUnitCoeff Kb S ↦
      ((Additive.toMul a : sUnits Kb S) : Kbˣ).val) h
    change τ.1 (((u : Kbˣ) : Kb) ^ n) = ((u : Kbˣ) : Kb) ^ n at he
    rw [← hz, map_pow] at he
    apply Subtype.ext
    simpa using! he
  have hres : IsLocalRing.residue W (τ • z) = IsLocalRing.residue W z := by
    rw [IsLocalRing.ResidueField.residue_smul]
    exact congrArg (fun f : IsLocalRing.ResidueField W ≃+* IsLocalRing.ResidueField W ↦
      f (IsLocalRing.residue W z)) hτ
  -- The other factor of (τz)ⁿ − zⁿ reduces to n zⁿ⁻¹, a unit.
  have heq : τ • z = z := by
    have hs := geom_sum₂_mul (τ • z) z n
    rw [hpow, sub_self] at hs
    refine sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left fun hzero ↦ ?_)
    have hsum := congrArg (IsLocalRing.residue W) hzero
    simp only [map_sum, map_mul, map_pow, hres, geom_sum₂_self, _root_.map_zero] at hsum
    exact mul_ne_zero hnW (pow_ne_zero _ ((IsLocalRing.residue_ne_zero_iff_isUnit z).mpr hu)) hsum
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  change τ.1 ((u : Kbˣ) : Kb) = ((u : Kbˣ) : Kb)
  rw [← hz]
  exact congrArg Subtype.val heq

end SUnitRoots

section Goals

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime'' {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

local instance (S : Finset ℕ) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction Gal(Kb/K) A] [ContinuousSMul Gal(Kb/K) A] :
    ContinuousSMul (GalS K Kb S) (FixedPoints.addSubgroup (ramKernel K Kb S) A) :=
  continuousSMul_quotient_fixedPoints_addSubgroup _ _

local instance : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic

set_option hygiene false in
/-- The `S`-idèles `J_S`, as a type (`idelesS` is `DiscreteMod.of` of it). -/
local notation "JS" => FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)

set_option hygiene false in
/-- `Hⁿ(G_{K,S}, X)`. -/
local notation "HG[" n ", " X "]" =>
  continuousCohomology n (ofDiscreteModule ℤ (GalS K Kb S) X)

set_option hygiene false in
/-- The Cartier dual `Hom(M, μ_{#M}(K_S))` of `M`. -/
local notation "MD" =>
  InternalHom (GalS K Kb S) M
    (FixedPoints.addSubgroup (ramKernel K Kb S) (Additive (rootsOfUnity (Nat.card M) Kb)))

set_option hygiene false in
/-- `Hⁿ(K_v, M)` at the place of `K` given by `ι p i`. -/
local notation "HL[" n ", " p ", " i "]" =>
  continuousCohomology n (TopRep.res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)
    (ofDiscreteModule ℤ (GalS K Kb S) M))

set_option hygiene false in
/-- The localization `Hⁿ(G_{K,S}, X) → Hⁿ(K_v, X)` at the place given by `ι p i` (`locS`). -/
local notation "LOC[" n ", " X ", " p ", " i "]" =>
  (locS (ι p i) (S : Set ℕ) (ofDiscreteModule ℤ (GalS K Kb S) X) n).hom

set_option hygiene false in
/-- The evaluation pairing `M × M^D → μ_{#M}` over the completion given by `ι p i`. -/
local notation "PL[" p ", " i "]" =>
  (cartierPairing K Kb (S : Set ℕ) M).res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)

/-- **Standard result.** `(G_S, C_S)` is a class formation for the primes of `S`, and its global
invariant is the sum of the local invariants. Let `K` be a number field, `S` a finite set of
rational primes, and for each `p ∈ S` let `L_{p,i}` (`i ∈ I p`) be the completions of `K` at the
places above `p` (`hL`: `ℚ_p ⊗_ℚ K ≅ ∏_i L_{p,i}`), with `K`-embeddings `ι p i : K̄ → L̄_{p,i}`.
Then there are invariant maps `inv U : H²(U, C_S) → ℚ/ℤ` making `(G_S, C_S)` a `p`-class formation
(`DiscreteMod.IsPClassFormation`) for every prime `p ∈ S`, and injective maps
`invL : Br L_{p,i} → ℚ/ℤ` (the local invariants), such that for every `t ∈ H²(G_S, J_S)` of odd
order, `inv(π_* t) = ∑_{p,i} invL(t_{p,i})`, where `π : J_S → C_S` is the quotient map and
`t_{p,i} ∈ Br L_{p,i}` is the local component of `t` (`resPlace`), computed through the comparison
`c` of `Ext` with continuous cohomology. The real places do not appear because `Br ℝ = ℤ/2` and
`Br ℂ = 0` have no elements of odd order.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Proposition 4.2,
p. 50 (`(G_S, C_S)` is a `P`-class formation, and `P` contains every prime `ℓ` such that `S`
contains the places above `ℓ`, p. 48); the global invariant restricts to the local invariant at
every place (Milne, Chapter I, Example 1.6 (c), p. 19, after J. Tate, *Global class field theory*,
in Cassels–Fröhlich, *Algebraic Number Theory*, Chapter VII, §11), and `H²(G_S, J_S)` is the sum
of the local Brauer groups over the places of `S` by Shapiro's lemma. Piece B (B-exist) of the
plan on issue #1768. Searched Mathlib, TauCeti, openai/math and ClassFieldTheory. TauCeti has
class formations on finite layers, `TauCeti.ClassFieldTheory.ClassFormation`
(`NumberTheory/ClassFieldTheory/Formation/ClassFormation.lean`), with the invariant maps as data,
the Tate isomorphism `tateIso` and the Artin map `artinMap` (`ker_artinMap`,
`surjective_artinMap`), but without `Ext` and without an instance for idèle classes; none has the
idèle class formation of `G_S`. ClassFieldTheory has the class-field axiom for idèle classes,
without `Ext`. -/
theorem exists_isPClassFormation_ideleClassesS (S : Finset ℕ)
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) (c : ExtComparison (GalS K Kb S)) :
    ∃ inv : ∀ U : Subgroup (GalS K Kb S),
        DiscreteMod.cohSub U (ideleClassesS K Kb S) 2 →+ AddCircle (1 : ℚ),
      (∀ p ∈ S, p.Prime → DiscreteMod.IsPClassFormation p (ideleClassesS K Kb S) inv) ∧
      ∃ invL : ∀ p i, Br (Lw p i) →+ AddCircle (1 : ℚ), (∀ p i, Function.Injective (invL p i)) ∧
        ∀ t : Ext (DiscreteMod.trivialZ (GalS K Kb S)) (idelesS K Kb S) 2,
          (∃ m : ℕ, Odd m ∧ m • t = 0) →
          DiscreteMod.invTop inv (t.comp (Ext.mk₀ (cokernel.π (unitsToIdelesS K Kb S)))
            (add_zero 2)) =
            ∑ p, ∑ i, invL p i (resPlace K Kb S p (Lw p i) (ι p i) (c.iso 2 JS t)) := by
  sorry

/-- **Standard result.** The reciprocity input of Tate–Nakayama for `(G_S, C_S)`: for any
invariant maps making `(G_S, C_S)` a `p`-class formation for every prime `p ∈ S`, every prime
`p ∈ S`, every open subgroup `U` of `G_S` and every `m`, the map
`α¹(U, ℤ/p^m) : Ext¹_U(ℤ/p^m, C_S) → Hom(H¹(U, ℤ/p^m), ℚ/ℤ)` is bijective. (It says that the
reciprocity map `C_S^U → U^ab` induces `C_S^U / p^m ≅ U^ab / p^m`; any two such invariant maps
differ on `p`-primary parts by a `p`-adic unit, so the statement does not depend on them.)

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Lemma 4.5,
p. 51, and the first paragraph of the proof of Theorem 4.6, p. 53 (applied to the finite
subextensions of `K_S`, whose groups `G_{S}` are the open subgroups `U`). Piece B (B-rec) of the
plan on issue #1768.
Searched as for `exists_isPClassFormation_ideleClassesS`. On the finite layers, the reciprocity
isomorphism `C_S(L)/N ≅ Gal(L'/L)^ab` behind it is TauCeti's `ker_artinMap` and
`surjective_artinMap` (`NumberTheory/ClassFieldTheory/Formation/ArtinMap.lean`), for a
`TauCeti.ClassFieldTheory.ClassFormation`. -/
theorem bijective_alphaMap_one_ideleClassesS (S : Finset ℕ)
    (inv : ∀ U : Subgroup (GalS K Kb S),
      DiscreteMod.cohSub U (ideleClassesS K Kb S) 2 →+ AddCircle (1 : ℚ))
    (hinv : ∀ p ∈ S, p.Prime → DiscreteMod.IsPClassFormation p (ideleClassesS K Kb S) inv)
    (p : ℕ) (hp : p ∈ S) (hpp : p.Prime) (U : Subgroup (GalS K Kb S))
    (hU : IsOpen (U : Set (GalS K Kb S))) (m : ℕ) :
    Function.Bijective
      (DiscreteMod.alphaMap (inv U) (DiscreteMod.trivialZMod U (p ^ m)) 1 (by norm_num)) := by
  sorry

set_option hygiene false in
/-- The `S`-units `E_S` of `K_S`, as a type (`unitsS` is `DiscreteMod.of` of it). -/
local notation "ES" => FixedPoints.addSubgroup (ramKernel K Kb S) (SUnitCoeff Kb S)

-- Keep `[NumberField K]` and `[CharZero Kb]` in the statement, though the proof is more general.
set_option linter.unusedSectionVars false in
/-- **Standard result.** `E_S` is divisible by every integer whose prime factors lie in `S`: if
`x ∈ E_S` and `n` is such an integer, then `x = n • y` for some `y ∈ E_S` (written additively).
The `n`-th roots of `x` generate an extension of `K_S` unramified outside `S` and the infinite
places (Kummer theory), so they lie in `K_S`, and they are again `S`-units.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, proof of
Lemma 4.12 (a), p. 59 ("`E_S` is divisible by all integers that are units in `R_{K,S}`"). Piece
C-2 of the split on issue #2380. Searched Mathlib, TauCeti and openai/math: none has `E_S`. -/
theorem exists_nsmul_eq_of_unitsS (S : Finset ℕ) {n : ℕ} (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S)
    (x : ES) : ∃ y : ES, n • y = x := by
  have hn : 0 < n := by
    by_contra! h
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
    have hpS := hS p hprime (by rw [Nat.eq_zero_of_le_zero h]; exact dvd_zero _)
    exact Nat.not_succ_le_self _ (hp.trans (Finset.le_sup (f := id) hpS))
  let u := (Additive.toMul x.val : sUnits Kb S)
  let := IsAlgClosure.isAlgClosed K (K := Kb)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((u : Kbˣ) : Kb) hn
  have ha0 : a ≠ 0 := fun h ↦ (u : Kbˣ).ne_zero (ha.symm.trans (by rw [h, zero_pow hn.ne']))
  let v := Units.mk0 a ha0
  have hv : v ^ n = (u : Kbˣ) := Units.ext ha
  let y : SUnitCoeff Kb S := Additive.ofMul
    (⟨v, sUnits_of_pow hn (hv.symm ▸ u.property)⟩ : sUnits Kb S)
  have hy : n • y = x.val := Additive.toMul.injective (Subtype.ext hv)
  -- Every conjugate of y is fixed by inertia since its n-th power is a conjugate of x.
  let T := MulAction.stabilizer Gal(Kb/K) y
  have hle : ramKernel K Kb S ≤ T := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      (Subgroup.isClosed_of_isOpen T (stabilizer_isOpen _ _))
    refine le_trans (Subgroup.normalClosure_le_normal ?_) T.normalCore_le
    intro σ hσ g
    have hmem : σ ∈ ramKernel K Kb S :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ)
    have hg : σ • (n • (g⁻¹ • y)) = n • (g⁻¹ • y) := by
      rw [smul_comm n g⁻¹, hy]
      exact (g⁻¹ • x : ES).property ⟨σ, hmem⟩
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inertia_fix_sUnit hn.ne' hS hσ _ hg,
      smul_inv_smul]
  exact ⟨⟨y, fun σ ↦ hle σ.property⟩, Subtype.ext hy⟩

/-- **Standard result.** `J_S` is divisible by every odd integer whose prime factors lie in `S`:
if `x ∈ J_S` and `n` is such an integer, then `x = n • y` for some `y ∈ J_S` (written additively).
At the real places this holds because `ℝˣ` is divisible by odd integers. At the places above
`p ∈ S`, the multiplicative group of the completion of `K_S` is `q`-divisible for every prime
`q ∈ S`; since `(K_S ⊗_ℚ ℚ_p)ˣ` is the colimit of the groups `∏_{w ∣ p} L_wˣ` over the finite
extensions `L ⊆ K_S` of `K`, the `n`-th roots already lie in one of them.

J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Corollary 10.11.6 and its proof, p. 710 (if `S ⊇ S_q ∪ S_∞`, then `(k_S)_𝔭ˣ` is `q`-divisible for
every `𝔭 ∈ S(k_S)`), applied to each prime `q ∣ n`. Piece C-2 of the split on issue #2380.
Searched Mathlib, TauCeti and openai/math: none has `J_S`. -/
theorem exists_nsmul_eq_of_idelesS (S : Finset ℕ) {n : ℕ} (hn : Odd n)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) (x : JS) : ∃ y : JS, n • y = x :=
  exists_nsmul_eq_of_forall_prime hn.pos.ne' (fun q hq hqn y ↦
    exists_nsmul_eq_of_idelesS_prime K Kb S hq (hS q hq hqn) (hn.of_dvd_nat hqn) y) x

/-- **Local inflation for the decomposition subgroup.** Suppose `L` is a completion of `K`
above a prime of `S`, expressed by surjectivity of `ℚ_p ⊗_ℚ K → L`. For finite discrete
`G_S`-modules of odd order supported on `S`, inflation from the image of `G_L` to `G_L`
is bijective in positive degrees.

This is the local passage in Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I,
proof of Lemma 4.13, p. 60. The kernel acts trivially on `M`. For each prime `q ∣ #M`,
the fixed field of the kernel contains the `q`-th roots of unity and has
`q`-divisible multiplicative group (Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, 2nd ed., Corollary 10.11.6 and its proof). Kummer theory kills degree one,
and the local invariant kills degree two in the limit along the cyclotomic tower.
Higher degrees vanish by local cohomological dimension. Apply Hochschild–Serre.
This needs further decomposition. -/
theorem bijective_decompInflation (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M))
    (p : S.filter Nat.Prime) (L : Type) [Field L] [CharZero L] [Algebra K L]
    [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (hL : Function.Surjective (Algebra.TensorProduct.productMap
      (algebraMap ℚ_[p] L).toRatAlgHom (algebraMap K L).toRatAlgHom))
    (ι : Kb →ₐ[K] AlgebraicClosure L) (r : ℕ) (hr : 1 ≤ r) :
    Function.Bijective (decompInflation K Kb S L M ι r) := by
  sorry

/-- **Shapiro for idèles with Cartier dual coefficients.** Restriction to the decomposition
subgroups followed by evaluation gives an isomorphism in every positive degree.

This is the Shapiro step in Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I,
proof of Lemma 4.13, pp. 59–60, applied to `M^D`. The factors of the idèles above each
place are permuted transitively, so in the limit over the finite Galois layers `J_S` is the
product of the modules coinduced from the decomposition groups (`existsUnique_ideles`).
Evaluation identifies `Hom(M^D, J_S)` with the product of the modules coinduced from `M`, and
Shapiro's lemma applies (`bijective_map_of_coinduced`). The archimedean decomposition groups
have order at most two, so they contribute nothing in positive degrees, as the order of `M`
is odd. -/
theorem bijective_cartierIdeleDecomp (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M))
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) (r : ℕ) (hr : 1 ≤ r) :
    Function.Bijective (fun y : HG[r, InternalHom (GalS K Kb S) MD JS] ↦
      fun p i ↦ cartierIdeleDecomp K Kb S (Lw p i) M p (ι p i) hS r y) := by
  classical
  -- Embeddings for the archimedean places, and evaluation of an idèle at such a place.
  let κ (w : MaximalSpectrum (ℝ ⊗[ℚ] K)) : Kb →ₐ[K] AlgebraicClosure (ArchField K w) :=
    IsAlgClosed.lift
  let qA (w : MaximalSpectrum (ℝ ⊗[ℚ] K)) : JS →+ UnitsCoeff (ArchField K w) :=
    (MonoidHom.toAdditive (Units.map
      ((sepClosureEquivAlgClosure (ArchField K w)).symm.toRingEquiv.toRingHom.comp
        ((semilocalPlace K ℝ (ArchField K w) (κ w)).toRingHom.comp
          (RingHom.snd (∀ q : S.filter Nat.Prime, Kb ⊗[ℚ] ℚ_[q]) (Kb ⊗[ℚ] ℝ)))).toMonoidHom)).comp
      (AddSubgroup.subtype _)
  -- The defining relation of the evaluation maps, at all the places of `S ∪ {∞}`.
  let R : ((Σ p, I p) ⊕ MaximalSpectrum (ℝ ⊗[ℚ] K)) → M → MD → JS → Prop
    | .inl j, m, φ, x => rootsPlace K Kb (Lw j.1 j.2) (Nat.card M) (ι j.1 j.2)
        (φ.toAddMonoidHom m).val = idelePlace K Kb S j.1 (Lw j.1 j.2) (ι j.1 j.2) x.val
    | .inr w, m, φ, x => rootsPlace K Kb (ArchField K w) (Nat.card M) (κ w)
        (φ.toAddMonoidHom m).val = qA w x
  let D : ((Σ p, I p) ⊕ MaximalSpectrum (ℝ ⊗[ℚ] K)) → Subgroup (GalS K Kb S)
    | .inl j => decompGroupS (ι j.1 j.2) (S : Set ℕ)
    | .inr w => decompGroupS (κ w) (S : Set ℕ)
  have hmul (g : GalS K Kb S) (φ : MD) (m : M) :
      (g • φ).toAddMonoidHom (g • m) = g • φ.toAddMonoidHom m :=
    InternalHom.evalPairing_equivariant g φ m
  have hqA (w) (σ : Field.absoluteGaloisGroup (ArchField K w)) (x : JS) :
      qA w (decompHomS (κ w) (S : Set ℕ) σ • x) =
        absoluteGaloisGroupRestrictEquiv (ArchField K w) σ • qA w x := by
    apply Additive.toMul.injective
    apply Units.ext
    exact (congrArg (sepClosureEquivAlgClosure (ArchField K w)).symm
      (semilocalPlace_tensorGal K ℝ (κ w) σ _)).trans
      (sepClosureEquivAlgClosure_symm_apply_smul (ArchField K w) σ _)
  let πA (w : MaximalSpectrum (ℝ ⊗[ℚ] K)) : InternalHom (GalS K Kb S) MD JS →+ M :=
    (cartierEvalPlace K Kb S (ArchField K w) M (κ w) hS).symm.toAddMonoidHom.comp
      ((AddMonoidHom.compHom (qA w)).comp (InternalHom.evalPairing (GalS K Kb S)))
  have hπA (w) (a : InternalHom (GalS K Kb S) MD JS) (m : M) :
      πA w a = m ↔ ∀ φ, R (.inr w) m φ (a.toAddMonoidHom φ) :=
    ((cartierEvalPlace K Kb S (ArchField K w) M (κ w) hS).symm_apply_eq.trans
      DFunLike.ext_iff).trans (forall_congr' fun φ ↦ eq_comm)
  have hπAsmul (w) (g : decompGroupS (κ w) (S : Set ℕ)) (a : InternalHom (GalS K Kb S) MD JS) :
      πA w ((g : GalS K Kb S) • a) = (g : GalS K Kb S) • πA w a := by
    obtain ⟨_, σ, rfl⟩ := g
    refine (hπA w _ _).mpr fun φ ↦ ?_
    obtain ⟨ψ, rfl⟩ := MulAction.surjective (decompHomS (κ w) (S : Set ℕ) σ) φ
    have h1 : ((decompHomS (κ w) (S : Set ℕ) σ) • a).toAddMonoidHom
        ((decompHomS (κ w) (S : Set ℕ) σ) • ψ) =
        (decompHomS (κ w) (S : Set ℕ) σ) • a.toAddMonoidHom ψ :=
      InternalHom.evalPairing_equivariant _ a ψ
    refine (congrArg (fun z : FixedPoints.addSubgroup (ramKernel K Kb S)
      (RootsCoeff Kb (Nat.card M)) ↦ rootsPlace K Kb (ArchField K w) (Nat.card M) (κ w) z.val)
      (hmul _ ψ _)).trans ?_
    refine (rootsPlace_decompHomS_smul K Kb S (ArchField K w) (Nat.card M) (κ w) σ _).trans ?_
    refine Eq.trans ?_ (congrArg (qA w) h1).symm
    exact (congrArg _ ((hπA w a _).mp rfl ψ)).trans (hqA w σ _).symm
  let f : ∀ j, TopRep.res (D j).subtype
      (ofDiscreteModule ℤ (GalS K Kb S) (InternalHom (GalS K Kb S) MD JS)) ⟶
        TopRep.res (D j).subtype (ofDiscreteModule ℤ (GalS K Kb S) M)
    | .inl j => cartierIdeleDecompHom K Kb S (Lw j.1 j.2) M j.1 (ι j.1 j.2) hS
    | .inr w => TopRep.ofHom
        { toContinuousLinearMap := ⟨(πA w).toIntLinearMap, continuous_of_discreteTopology⟩
          isIntertwining' g := by
            ext a
            exact hπAsmul w g a }
  have hD (j) : IsClosed (D j : Set (GalS K Kb S)) := by
    rcases j with j | w
    · exact (isCompact_range (decompHomS (ι j.1 j.2) (S : Set ℕ)).continuous).isClosed
    · exact (isCompact_range (decompHomS (κ w) (S : Set ℕ)).continuous).isClosed
  -- The values `ι ((g • φ) (c g))` form an equivariant function of `g`.
  have hval (L : Type) [Field L] [CharZero L] [Algebra K L] (ι : Kb →ₐ[K] AlgebraicClosure L)
      (c : GalS K Kb S → M) (hc : IsLocallyConstant c)
      (hcD : ∀ (d : decompGroupS ι (S : Set ℕ)) g, c ((d : GalS K Kb S) * g) =
        (d : GalS K Kb S) • c g) (φ : MD) :
      IsLocallyConstant (fun g ↦ ι (((g • φ).toAddMonoidHom (c g)).val.toMul.val : Kbˣ).val) ∧
      ∀ (σ : Gal(AlgebraicClosure L/L)) g,
        ι (((((decompHomS ι (S : Set ℕ) σ * g) • φ).toAddMonoidHom
          (c (decompHomS ι (S : Set ℕ) σ * g))).val.toMul.val : Kbˣ).val) =
        σ (ι (((g • φ).toAddMonoidHom (c g)).val.toMul.val : Kbˣ).val) := by
    have h1 : IsLocallyConstant fun g : GalS K Kb S ↦ g • φ :=
      (IsLocallyConstant.iff_continuous _).mpr (continuous_id.smul continuous_const)
    refine ⟨(h1.prodMk hc).comp
      fun x : MD × M ↦ ι ((x.1.toAddMonoidHom x.2).val.toMul.val : Kbˣ).val, fun σ g ↦ ?_⟩
    have h2 : ((decompHomS ι (S : Set ℕ) σ * g) • φ).toAddMonoidHom
        (c (decompHomS ι (S : Set ℕ) σ * g)) =
        decompHomS ι (S : Set ℕ) σ • (g • φ).toAddMonoidHom (c g) := by
      rw [mul_smul, ← hmul]
      exact congrArg _ (hcD ⟨_, σ, rfl⟩ g)
    exact (congrArg (fun z : FixedPoints.addSubgroup (ramKernel K Kb S)
      (RootsCoeff Kb (Nat.card M)) ↦ ι (z.val.toMul.val : Kbˣ).val) h2).trans
      (decompHom_spec ι σ _)
  have hR (c : ((Σ p, I p) ⊕ MaximalSpectrum (ℝ ⊗[ℚ] K)) → GalS K Kb S → M)
      (hc : ∀ j, IsLocallyConstant (c j))
      (hcD : ∀ j (d : D j) g, c j ((d : GalS K Kb S) * g) = (d : GalS K Kb S) • c j g) (φ : MD) :
      ∃! x : JS, ∀ j g, R j (c j g) (g • φ) (g • x) := by
    have key := existsUnique_ideles S hL ι κ
      (fun p i g ↦ ι p i (((g • φ).toAddMonoidHom (c (.inl ⟨p, i⟩) g)).val.toMul.val : Kbˣ).val)
      (fun p i ↦ (hval _ (ι p i) _ (hc _) (hcD (.inl ⟨p, i⟩)) φ).1)
      (fun p i ↦ (hval _ (ι p i) _ (hc _) (hcD (.inl ⟨p, i⟩)) φ).2)
      (fun p i g ↦ (map_ne_zero (ι p i)).mpr (Units.ne_zero _))
      (fun w g ↦ κ w (((g • φ).toAddMonoidHom (c (.inr w) g)).val.toMul.val : Kbˣ).val)
      (fun w ↦ (hval _ (κ w) _ (hc _) (hcD (.inr w)) φ).1)
      (fun w ↦ (hval _ (κ w) _ (hc _) (hcD (.inr w)) φ).2)
      (fun w g ↦ (map_ne_zero (κ w)).mpr (Units.ne_zero _))
    refine (existsUnique_congr fun x ↦ ?_).mp key
    constructor
    · rintro ⟨h1, h2⟩ (⟨p, i⟩ | w) g
      · exact Additive.toMul.injective (Units.ext
          (congrArg (sepClosureEquivAlgClosure (Lw p i)).symm (h1 p i g).symm))
      · exact Additive.toMul.injective (Units.ext
          (congrArg (sepClosureEquivAlgClosure (ArchField K w)).symm (h2 w g).symm))
    · refine fun h ↦ ⟨fun p i g ↦ ?_, fun w g ↦ ?_⟩
      · exact ((sepClosureEquivAlgClosure (Lw p i)).symm.injective
          (congrArg (fun u : UnitsCoeff (Lw p i) ↦ u.toMul.val) (h (.inl ⟨p, i⟩) g))).symm
      · exact ((sepClosureEquivAlgClosure (ArchField K w)).symm.injective
          (congrArg (fun u : UnitsCoeff (ArchField K w) ↦ u.toMul.val) (h (.inr w) g))).symm
  have hbij := bijective_map_of_coinduced D hD f
    (existsUnique_internalHom D R
      (fun j m φ ψ x y hx hy ↦ by
        rcases j with j | w
        · exact (_root_.map_add (rootsPlace K Kb (Lw j.1 j.2) (Nat.card M) (ι j.1 j.2)) _ _).trans
            ((congrArg₂ (· + ·) hx hy).trans (_root_.map_add
              (idelePlace K Kb S j.1 (Lw j.1 j.2) (ι j.1 j.2)) _ _).symm)
        · exact (_root_.map_add (rootsPlace K Kb (ArchField K w) (Nat.card M) (κ w)) _ _).trans
            ((congrArg₂ (· + ·) hx hy).trans (_root_.map_add (qA w) _ _).symm))
      (fun j a ↦ (f j).hom a)
      (fun j a m ↦ by
        rcases j with j | w
        · exact ((cartierEvalPlace K Kb S (Lw j.1 j.2) M (ι j.1 j.2) hS).symm_apply_eq.trans
            DFunLike.ext_iff).trans (forall_congr' fun φ ↦ eq_comm)
        · exact hπA w a m)
      hR) r
  -- The archimedean places do not contribute.
  have hA (w) : Subsingleton (continuousCohomology r (TopRep.res (D (.inr w)).subtype
      (ofDiscreteModule ℤ (GalS K Kb S) M))) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have : CompactSpace (D (.inr w)) := isCompact_iff_compactSpace.mp (hD (.inr w)).isCompact
    exact subsingleton_continuousCohomology_of_card_dvd_two
      ((Subgroup.card_range_dvd _).trans (natCard_absoluteGaloisGroup_archField_dvd K w)) _ hodd n
  refine ⟨fun x y hxy ↦ hbij.injective (funext fun j ↦ ?_), fun z ↦ ?_⟩
  · rcases j with ⟨p, i⟩ | w
    · exact congrFun (congrFun hxy p) i
    · exact Subsingleton.elim _ _
  · obtain ⟨y, hy⟩ := hbij.surjective (Sum.rec (fun j ↦ z j.1 j.2) fun w ↦ 0)
    exact ⟨y, funext fun p ↦ funext fun i ↦ congrFun hy (.inl ⟨p, i⟩)⟩

/-- **Shapiro comparison for the Cartier dual into the idèles.** For a finite module
`M` of odd order with all prime factors in `S`, the product of the place maps
`cartierIdeleLoc` is bijective in every positive degree.

This is the internal Hom form of the comparison in Milne, *Arithmetic Duality Theorems*,
2nd ed., Chapter I, proof of Lemma 4.13, pp. 59–61, for finite `S` and the module `M^D`. We
use the cohomology of the internal hom as in Chapter 0, Example 0.8. On finite Galois
layers the factors above one place are induced from a decomposition group. In the limit
the local comparison must also identify its cohomology with that of the absolute local
Galois group. See `bijective_cartierIdeleDecomp` for Shapiro and
`bijective_decompInflation` for the local comparison. -/
theorem bijective_cartierIdeleLoc (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M))
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) (r : ℕ) (hr : 1 ≤ r) :
    Function.Bijective (fun y : HG[r, InternalHom (GalS K Kb S) MD JS] ↦
      fun p i ↦ cartierIdeleLoc K Kb S (Lw p i) M p (ι p i) hS r y) := by
  have hs (p : S.filter Nat.Prime) (i : I p) :
      Function.Surjective (Algebra.TensorProduct.productMap
        (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom (algebraMap K (Lw p i)).toRatAlgHom) := by
    intro y
    classical
    obtain ⟨x, hx⟩ := (hL p).surjective (Pi.single i y)
    exact ⟨x, (congrFun hx i).trans (Pi.single_eq_same i y)⟩
  have hi (p : S.filter Nat.Prime) (i : I p) :=
    bijective_decompInflation K Kb S M hS hodd p (Lw p i) (hs p i) (ι p i) r hr
  have h := (Function.Bijective.piMap fun p ↦ Function.Bijective.piMap (hi p)).comp
    (bijective_cartierIdeleDecomp K Kb S M hS hodd I Lw hL ι r hr)
  simp only [cartierIdeleLoc_eq_inflation]
  exact h

/-- The cohomology of `Hom(M^D, E_S)` and `Hom(M^D, J_S)`, the Galois-cohomological form of
`exists_ext_dual_ideles_equiv_cup`. Let `K`, `S`, `M` (finite, of odd order with prime factors
in `S`), `M^D`, `L_{p,i}` and `ι p i` be as there. Then there are
* isomorphisms `e_r : H^r(G_S, Hom(M^D, E_S)) ≃+ H^r(G_S, M)`;
* maps `κ_r : H^r(G_S, Hom(M^D, J_S)) → ∏_{p,i} H^r(L_{p,i}, M)`, bijective for `r = 1, 2`,
  while `H^r(G_S, Hom(M^D, J_S)) = 0` for `r ≥ 3`;

such that `κ_r` composed with `E_S → J_S` is the localization of `e_r`, and such that for
`z ∈ H^{2-r}(G_S, M^D)` and `y ∈ H^r(G_S, Hom(M^D, J_S))` (`r = 1, 2`), the local component of the
cup product `y ∪ z ∈ H²(G_S, J_S)` (through the evaluation pairing `Hom(M^D, J_S) × M^D → J_S`) at
`(p, i)` is the image under the Kummer map of the local cup product of `κ_r(y)_{p,i}` and the
localization of `z`, in the same order.

Behind it: `Hom(M^D, E_S) = M` because `μ_{#M} ⊆ E_S` (double duality); `Hom(M^D, J_S)` is the
product over the places of `S` of modules induced from the decomposition groups, so its cohomology
is the product of the cohomology of the decomposition groups (Shapiro); those agree with the
cohomology of the local Galois groups `G_{L_{p,i}}` on `#M`-torsion modules, and
`H^r(L_{p,i}, M) = 0` for `r ≥ 3`. J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I,
Lemmas 4.12 and 4.13, p. 59, and the proof of Theorem 4.10 for the cup products. Piece C-4 of the
split on issue #2380. The signs are conventions; `e` and `κ` are only asked to exist. -/
theorem exists_cohomology_internalHom_dual_ideles_equiv (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M))
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) :
    ∃ (e : ∀ r, HG[r, InternalHom (GalS K Kb S) MD ES] ≃+ HG[r, M])
      (κ : ∀ r, HG[r, InternalHom (GalS K Kb S) MD JS] →+ ∀ p i, HL[r, p, i]),
      Function.Bijective (κ 1) ∧ Function.Bijective (κ 2) ∧
      (∀ r, 3 ≤ r → Subsingleton HG[r, InternalHom (GalS K Kb S) MD JS]) ∧
      (∀ r (y : HG[r, InternalHom (GalS K Kb S) MD ES]) p i,
        κ r ((ContinuousCohomology.coeffMap
          (internalHomPostcomp MD (fixedPointsMap (sUnitsToIdeles Kb S K))) r).hom y) p i =
          LOC[r, M, p, i] (e r y)) ∧
      (∀ (z : HG[1, MD]) (y : HG[1, InternalHom (GalS K Kb S) MD JS]) p i,
        resPlace K Kb S p (Lw p i) (ι p i) ((evalTopPairing MD JS).flip.cup 1 1 y z) =
          kummerPlace K Kb S (Lw p i) (Nat.card M) (ι p i)
            (PL[p, i].cup 1 1 (κ 1 y p i) (LOC[1, MD, p, i] z))) ∧
      ∀ (z : HG[0, MD]) (y : HG[2, InternalHom (GalS K Kb S) MD JS]) p i,
        resPlace K Kb S p (Lw p i) (ι p i) ((evalTopPairing MD JS).flip.cup 2 0 y z) =
          kummerPlace K Kb S (Lw p i) (Nat.card M) (ι p i)
            (PL[p, i].cup 2 0 (κ 2 y p i) (LOC[0, MD, p, i] z)) := by
  let κ (r : ℕ) : HG[r, InternalHom (GalS K Kb S) MD JS] →+ ∀ p i, HL[r, p, i] :=
    AddMonoidHom.pi fun p ↦ AddMonoidHom.pi fun i ↦
      cartierIdeleLoc K Kb S (Lw p i) M p (ι p i) hS r
  have hκ (r : ℕ) (hr : 1 ≤ r) : Function.Bijective (κ r) :=
    bijective_cartierIdeleLoc K Kb S M hS hodd I Lw hL ι r hr
  refine ⟨cartierUnitsCohomologyEquiv K Kb S M hS, κ, hκ 1 le_rfl, hκ 2 (by decide), ?_,
    fun r y p i ↦ cartierIdeleLoc_diagonal K Kb S (Lw p i) M p (ι p i) hS r y,
    fun z y p i ↦ cartierIdeleLoc_cup K Kb S (Lw p i) M p (ι p i) hS 1 1 y z,
    fun z y p i ↦ cartierIdeleLoc_cup K Kb S (Lw p i) M p (ι p i) hS 2 0 y z⟩
  intro r hr
  refine ⟨fun x y ↦ (hκ r (by omega)).injective (funext fun p ↦ funext fun i ↦ ?_)⟩
  have : Subsingleton HL[r, p, i] := by
    refine subsingleton_continuousCohomology_padic p (Lw p i) _ ?_ hr
    refine ⟨inferInstanceAs (Finite M), inferInstanceAs (DiscreteTopology M), ?_⟩
    change Continuous fun x : Field.absoluteGaloisGroup (Lw p i) × M ↦
      decompHomS (ι p i) (S : Set ℕ) x.1 • x.2
    exact ((decompHomS (ι p i) (S : Set ℕ)).continuous.comp continuous_fst).smul continuous_snd
  exact Subsingleton.elim _ _

/-- **Standard result.** `Ext` from the Cartier dual into `E_S` and `J_S`. Let `K` be a number
field, `S` a finite set of rational primes, `M` a finite discrete `G_S`-module of odd order whose
prime factors lie in `S`, `M^D = Hom(M, μ_{#M})` its Cartier dual, and `L_{p,i}`, `ι p i` as in
`exists_isPClassFormation_ideleClassesS`. Then there are
* isomorphisms `η_r : Ext^r_{G_S}(M^D, E_S) ≃ H^r(G_S, M)` for all `r`;
* maps `ε_r : Ext^r_{G_S}(M^D, J_S) → ∏_{p,i} H^r(L_{p,i}, M)`, bijective for `r = 1, 2`, while
  `Ext^r_{G_S}(M^D, J_S) = 0` for `r ≥ 3`;

such that `ε_r` composed with `E_S → J_S` is the localization of `η_r`, and such that for
`z ∈ Ext^{2-r}(ℤ, M^D) = H^{2-r}(G_S, M^D)` and `w ∈ Ext^r(M^D, J_S)` (`r = 1, 2`), the local
component (`resPlace`) of the Yoneda product `z ∘ w ∈ H²(G_S, J_S)` at `(p, i)` is the image under
the Kummer map `H²(L_{p,i}, μ_{#M}) → Br L_{p,i}` (`kummerPlace`) of the local cup product of
`ε_r(w)_{p,i}` and the localization of `z`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Lemma 4.12 (a)
and Lemma 4.13, p. 59, applied to `M^D`, for which Milne's `(M^D)^d = Hom(M^D, E_S)` is `M`
(`Ext^r_{G_S}(M^D, J_S)` is the product of the `H^r(K_v, M)` over the places of `S`, `r ≥ 1`; the
real places contribute nothing for `M` of odd order, and `H^r(K_v, M) = 0` for `r ≥ 3`), with the
localization maps `β^r_S` of p. 56, and the compatibility of Yoneda products with cup products
through the evaluation pairing used in the proof of Theorem 4.10 (Milne, Chapter I, §4). The
signs of these identifications are conventions; `η` and `ε` are only asked to exist. Piece C of
the plan on issue #1768, without the injectivity of the Kummer maps, which is
`injective_kummerPlace`. Proved from `exists_ext_equiv_internalHom` (C-1, `Ext` into a divisible
module is the cohomology of the internal hom), `exists_nsmul_eq_of_unitsS` and
`exists_nsmul_eq_of_idelesS` (C-2, `E_S` and `J_S` are `#M`-divisible) and
`exists_cohomology_internalHom_dual_ideles_equiv` (C-4, the statement for the cohomology of the
internal homs), following the split on issue #2380. Searched Mathlib, TauCeti, openai/math and
ClassFieldTheory: none has `Ext` of discrete modules into `E_S` or `J_S`. -/
theorem exists_ext_dual_ideles_equiv_cup (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M))
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) (c : ExtComparison (GalS K Kb S)) :
    ∃ (η : ∀ r, Ext (DiscreteMod.of (GalS K Kb S) MD) (unitsS K Kb S) r ≃+ HG[r, M])
      (ε : ∀ r, Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) r →+
        ∀ p i, HL[r, p, i]),
      Function.Bijective (ε 1) ∧ Function.Bijective (ε 2) ∧
      (∀ r, 3 ≤ r → Subsingleton (Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) r)) ∧
      (∀ r (u : Ext (DiscreteMod.of (GalS K Kb S) MD) (unitsS K Kb S) r) p i,
        ε r (u.comp (Ext.mk₀ (unitsToIdelesS K Kb S)) (add_zero r)) p i =
          LOC[r, M, p, i] (η r u)) ∧
      (∀ (z : Ext (DiscreteMod.trivialZ (GalS K Kb S)) (DiscreteMod.of (GalS K Kb S) MD) 1)
        (w : Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) 1) p i,
        resPlace K Kb S p (Lw p i) (ι p i) (c.iso 2 JS (z.comp w rfl)) =
          kummerPlace K Kb S (Lw p i) (Nat.card M) (ι p i)
            (PL[p, i].cup 1 1 (ε 1 w p i) (LOC[1, MD, p, i] (c.iso 1 MD z)))) ∧
      (∀ (z : Ext (DiscreteMod.trivialZ (GalS K Kb S)) (DiscreteMod.of (GalS K Kb S) MD) 0)
        (w : Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) 2) p i,
        resPlace K Kb S p (Lw p i) (ι p i) (c.iso 2 JS (z.comp w rfl)) =
          kummerPlace K Kb S (Lw p i) (Nat.card M) (ι p i)
            (PL[p, i].cup 2 0 (ε 2 w p i) (LOC[0, MD, p, i] (c.iso 0 MD z)))) := by
  have hMD (χ : MD) : Nat.card M • χ = 0 := by
    refine InternalHom.ext (AddMonoidHom.ext fun m ↦ ?_)
    rw [InternalHom.toAddMonoidHom_nsmul, InternalHom.toAddMonoidHom_zero,
      AddMonoidHom.nsmul_apply, AddMonoidHom.zero_apply, ← _root_.map_nsmul, card_nsmul_eq_zero',
      _root_.map_zero]
  have h1 := exists_ext_equiv_internalHom c MD ES JS (fixedPointsMap (sUnitsToIdeles Kb S K))
    hMD (exists_nsmul_eq_of_unitsS K Kb S hS) (exists_nsmul_eq_of_idelesS K Kb S hodd hS)
  obtain ⟨φ, φ', hnat, -, hcup⟩ := h1
  have h4 := exists_cohomology_internalHom_dual_ideles_equiv K Kb S M hS hodd I Lw hL ι
  obtain ⟨e, κ, hκ₁, hκ₂, hκ₃, hloc, hcup₁, hcup₂⟩ := h4
  refine ⟨fun r ↦ (φ r).trans (e r), fun r ↦ (κ r).comp (φ' r).toAddMonoidHom,
    hκ₁.comp (φ' 1).bijective, hκ₂.comp (φ' 2).bijective,
    fun r hr ↦ (φ' r).toEquiv.subsingleton_congr.mpr (hκ₃ r hr), fun r u p i ↦ ?_,
    fun z w p i ↦ ?_, fun z w p i ↦ ?_⟩
  · exact (congrArg (fun t ↦ κ r t p i) (hnat r u)).trans (hloc r (φ r u) p i)
  · exact (congrArg (resPlace K Kb S p (Lw p i) (ι p i)) (hcup 1 1 z w)).trans
      (hcup₁ (c.iso 1 MD z) (φ' 1 w) p i)
  · exact (congrArg (resPlace K Kb S p (Lw p i) (ι p i)) (hcup 0 2 z w)).trans
      (hcup₂ (c.iso 0 MD z) (φ' 2 w) p i)


/-- `Ext` from the Cartier dual into `E_S` and `J_S`, as in `exists_ext_dual_ideles_equiv_cup`,
together with the injectivity of the local Kummer maps `H²(L_{p,i}, μ_{#M}) → Br L_{p,i}`
(`injective_kummerPlace`). Piece C of the plan on issue #1768. -/
theorem exists_ext_dual_ideles_equiv (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M))
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) (c : ExtComparison (GalS K Kb S)) :
    ∃ (η : ∀ r, Ext (DiscreteMod.of (GalS K Kb S) MD) (unitsS K Kb S) r ≃+ HG[r, M])
      (ε : ∀ r, Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) r →+
        ∀ p i, HL[r, p, i]),
      Function.Bijective (ε 1) ∧ Function.Bijective (ε 2) ∧
      (∀ r, 3 ≤ r → Subsingleton (Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) r)) ∧
      (∀ r (u : Ext (DiscreteMod.of (GalS K Kb S) MD) (unitsS K Kb S) r) p i,
        ε r (u.comp (Ext.mk₀ (unitsToIdelesS K Kb S)) (add_zero r)) p i =
          LOC[r, M, p, i] (η r u)) ∧
      (∀ (z : Ext (DiscreteMod.trivialZ (GalS K Kb S)) (DiscreteMod.of (GalS K Kb S) MD) 1)
        (w : Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) 1) p i,
        resPlace K Kb S p (Lw p i) (ι p i) (c.iso 2 JS (z.comp w rfl)) =
          kummerPlace K Kb S (Lw p i) (Nat.card M) (ι p i)
            (PL[p, i].cup 1 1 (ε 1 w p i) (LOC[1, MD, p, i] (c.iso 1 MD z)))) ∧
      (∀ (z : Ext (DiscreteMod.trivialZ (GalS K Kb S)) (DiscreteMod.of (GalS K Kb S) MD) 0)
        (w : Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) 2) p i,
        resPlace K Kb S p (Lw p i) (ι p i) (c.iso 2 JS (z.comp w rfl)) =
          kummerPlace K Kb S (Lw p i) (Nat.card M) (ι p i)
            (PL[p, i].cup 2 0 (ε 2 w p i) (LOC[0, MD, p, i] (c.iso 0 MD z)))) ∧
      ∀ p i, Function.Injective (kummerPlace K Kb S (Lw p i) (Nat.card M) (ι p i)) := by
  have key := exists_ext_dual_ideles_equiv_cup K Kb S M hS hodd I Lw hL ι c
  obtain ⟨η, ε, h⟩ := key
  refine ⟨η, ε, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, fun p i ↦ ?_⟩
  exact injective_kummerPlace K Kb S (Lw p i) Nat.card_pos.ne' hS (ι p i)

end Goals

end SectionConjecture.Standard
