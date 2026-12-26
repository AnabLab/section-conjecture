import SectionConjecture.Standard.SIdeles
import SectionConjecture.Standard.PoitouTateSequence
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic

/-!
# Place maps for S-idèles and roots of unity

These maps induce the local components in the class formation and Kummer pairings.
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

end SectionConjecture.Standard
