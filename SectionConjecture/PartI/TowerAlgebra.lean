import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Algebra for the charts of the product of conjugate curves

Draft §§7–8, Theorem 7.5 and Lemma 8.2. The chart rings are finite
tensor products of finite-type algebras with twisted scalar maps. To
detect a constant coordinate, choose a valuation centered at its prime.
-/

namespace SectionConjecture

/-- A finite tensor product of finite-type commutative algebras is of finite
type. The images of the generators of its factors generate the tensor product. -/
theorem finiteType_piTensorProduct (R : Type*) [CommSemiring R] {ι : Type*} [Finite ι]
    (A : ι → Type*) [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Algebra.FiniteType R (A i)] :
    Algebra.FiniteType R (PiTensorProduct R A) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose s hs using fun i : ι => (inferInstance : Algebra.FiniteType R (A i)).out
  let ρ (i : ι) : A i →ₐ[R] PiTensorProduct R A := PiTensorProduct.singleAlgHom i
  let S : Set (PiTensorProduct R A) := ⋃ i, ρ i '' (s i : Set (A i))
  refine ⟨Subalgebra.fg_def.mpr ⟨S, Set.finite_iUnion
    (fun i ↦ (s i).finite_toSet.image (ρ i)), ?_⟩⟩
  let B := Algebra.adjoin R S
  have hB (i : ι) (x : A i) : ρ i x ∈ B := by
    have hle : Algebra.adjoin R (s i : Set (A i)) ≤ B.comap (ρ i) :=
      Algebra.adjoin_le (fun y hy ↦ Algebra.subset_adjoin (Set.mem_iUnion.mpr
        ⟨i, Set.mem_image_of_mem (ρ i) hy⟩))
    rw [hs i] at hle
    exact hle (show x ∈ (⊤ : Subalgebra R (A i)) by simp)
  have ht (x : ∀ i, A i) : PiTensorProduct.tprod R x ∈ B := by
    rw [← Finset.univ_prod_mulSingle x, PiTensorProduct.tprod_prod]
    refine prod_mem fun i _ ↦ ?_
    simpa only [ρ, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply] using hB i (x i)
  have hspan : Submodule.span R (Set.range (PiTensorProduct.tprod R)) ≤ B.toSubmodule :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr ht)
  rw [PiTensorProduct.span_tprod_eq_top] at hspan
  exact eq_top_iff.mpr (fun x _ ↦ hspan Submodule.mem_top)

/-- The finite tensor product is Noetherian over a Noetherian base, in particular
over the field of constants of the charts in draft §7, `thm:cutoff`. -/
theorem isNoetherianRing_piTensorProduct (R : Type*) [CommRing R] [IsNoetherianRing R]
    {ι : Type*} [Finite ι] (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Algebra.FiniteType R (A i)] : IsNoetherianRing (PiTensorProduct R A) := by
  have : Algebra.FiniteType R (PiTensorProduct R A) := finiteType_piTensorProduct R A
  exact Algebra.FiniteType.isNoetherianRing R (PiTensorProduct R A)

end SectionConjecture

namespace SectionConjecture.PartI


/-- Adjoining the image of a finitely generated subalgebra after extending
scalars is of finite type over the larger coefficient ring. The images of
the original generators suffice. -/
theorem finiteType_adjoin_image_of_fg {K C A M : Type*}
    [CommSemiring K] [CommSemiring C] [Semiring A] [Semiring M]
    [Algebra K C] [Algebra K A] [Algebra K M] [Algebra C M] [IsScalarTower K C M]
    (S : Subalgebra K A) (hS : S.FG) (j : A →ₐ[K] M) :
    Algebra.FiniteType C (Algebra.adjoin C (j '' (S : Set A))) := by
  obtain ⟨t, hfinite, rfl⟩ := Subalgebra.fg_def.mp hS
  change Algebra.FiniteType C (Algebra.adjoin C (((Algebra.adjoin K t).map j : Subalgebra K M) : Set M))
  rw [AlgHom.map_adjoin, Algebra.adjoin_adjoin_of_tower K]
  rw [← Subalgebra.fg_iff_finiteType]
  exact Subalgebra.fg_def.mpr ⟨j '' t, hfinite.image j, rfl⟩

/-- Finite type is preserved when the algebra structure is precomposed with
an isomorphism of its coefficient rings. -/
theorem finiteType_precomp_ringEquiv {R S A : Type*}
    [CommRing R] [CommRing S] [CommRing A] [Algebra S A]
    (e : R ≃+* S) (h : Algebra.FiniteType S A) :
    @Algebra.FiniteType R A _ _ ((algebraMap S A).comp e.toRingHom).toAlgebra :=
  (RingHom.finiteType_algebraMap.mpr h).comp
    (RingHom.FiniteType.of_surjective _ e.surjective)

/-- A prime `Q` of a domain `R ⊆ L` is the center of a valuation subring of `L`. -/
theorem exists_valuationSubring_center {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    (ι : R →+* L) (hι : Function.Injective ι) (Q : Ideal R) [Q.IsPrime] :
    ∃ V : ValuationSubring L, (∀ y, ι y ∈ V) ∧ ∀ y, V.valuation (ι y) < 1 ↔ y ∈ Q := by
  let f : Localization.AtPrime Q →+* L := IsLocalization.lift (M := Q.primeCompl) fun y =>
    isUnit_iff_ne_zero.mpr fun h => y.2 (by
      rw [(map_eq_zero_iff ι hι).mp h]
      exact Q.zero_mem)
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hf : ∀ y, f (algebraMap R _ y) = ι y := IsLocalization.lift_eq _
  refine ⟨A, fun y => hf y ▸ hA _, fun y => ?_⟩
  have h := A.valuation_lt_one_iff (f.codRestrict A.toSubring hA (algebraMap R _ y))
  rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff, isUnit_map_iff,
    ← _root_.mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q] at h
  rw [← hf]
  exact h.symm

end SectionConjecture.PartI
