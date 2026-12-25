import SectionConjecture.Standard.IdeleClassFormation
import SectionConjecture.Standard.CycloLevels
import SectionConjecture.Standard.GlobalEulerProduct

/-!
# The local Kummer maps are injective

Let `K` be a number field, `K̄` an algebraic closure, `S` a finite set of rational primes and
`K_S ⊆ K̄` the maximal extension unramified outside `S` and the infinite places. For a field `L` of
characteristic zero containing `K` and a `K`-embedding `ι : K̄ → L̄`, the local Kummer map
`kummerPlace : H²(L, μ_n(K_S)) → Br L` (in `IdeleClassFormation.lean`) is induced by
`μ_n(K_S) → (L̄)ˣ`, `ζ ↦ ι(ζ)`.

This file shows that it is injective when every prime factor of `n` lies in `S`
(`injective_kummerPlace`). In that case `K_S` contains `μ_n(K̄)`
(`fixedPoints_ramKernel_rootsOfUnity_eq_top`), so `ι` identifies `μ_n(K_S)` with `μ_n(L̄)` as
`G_L`-modules (`bijective_rootsPlaceMu`), and `H²(L, μ_n) → Br L` is injective by Hilbert 90
(`coeffMap_muToUnits_injective`).

This is the last condition of `exists_ext_dual_ideles_equiv` (piece C of the plan on issue #1768),
for `n = #M`.
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory

variable (K : Type) [Field K] (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  [CharZero Kb] (S : Finset ℕ) (L : Type) [Field L] [CharZero L] [Algebra K L]

local instance : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic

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

end SectionConjecture.Standard
