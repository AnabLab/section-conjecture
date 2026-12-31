import SectionConjecture.AbelianVarieties.Points
import OAI.AlgebraicGeometry.Stratification.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import OAI.AlgebraicGeometry.PlaneCurves.PolynomialAvoidance

/-!
# Countable avoidance on complex varieties

Noether normalization reduces nonvanishing at a complex point to simultaneous
nonvanishing of a countable family of polynomials in affine space. An affine open in the reduced
closed subscheme then gives a point in all the prescribed nonempty opens of the variety.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.AllHigh

/-- A countable family of nonzero regular functions on an integral affine complex variety
is simultaneously nonzero at some complex point. -/
theorem exists_complex_point_avoiding {R ι : Type} [CommRing R] [IsDomain R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R] [Countable ι] (f : ι → R) (hf : ∀ i, f i ≠ 0) :
    ∃ x : R →ₐ[ℂ] ℂ, ∀ i, x (f i) ≠ 0 := by
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg ℂ R
  let P := MvPolynomial (Fin n) ℂ
  let : Algebra P R := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral P R := ⟨hint⟩
  have hdiv (i : ι) : ∃ p : P, p ≠ 0 ∧ f i ∣ g p :=
    (Algebra.IsIntegral.isIntegral (R := P) (f i)).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero (hf i))
  choose p hp hpdvd using hdiv
  obtain ⟨t, ht⟩ := OAI.Nagata.Workers.W25.exists_complex_polynomial_avoidance_direct p hp
  let e : P →ₐ[ℂ] ℂ := MvPolynomial.aeval t
  let m := RingHom.ker e.toRingHom
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective e.toRingHom
    (fun z ↦ ⟨algebraMap ℂ P z, e.commutes z⟩)
  have hker : RingHom.ker (algebraMap P R) ≤ m := by
    change RingHom.ker g.toRingHom ≤ m
    rw [(RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hg]
    exact bot_le
  obtain ⟨q, hq, hqm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R) m hker
  let : Field (R ⧸ q) := Ideal.Quotient.field q
  have : Module.Finite ℂ (R ⧸ q) := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ q)
  let lift : (R ⧸ q) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let x : R →ₐ[ℂ] ℂ := lift.comp (Ideal.Quotient.mkₐ ℂ q)
  refine ⟨x, fun i hzero ↦ ht i ?_⟩
  have hxzero : x (g (p i)) = 0 := by
    obtain ⟨a, ha⟩ := hpdvd i
    rw [ha, map_mul, hzero, zero_mul]
  have hmem : p i ∈ q.under P := by
    change g (p i) ∈ q
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply lift.injective
    change lift (Ideal.Quotient.mk q (g (p i))) = lift 0
    rw [map_zero]
    exact hxzero
  rw [hqm] at hmem
  exact hmem

open AlgebraicGeometry CategoryTheory SAV TopologicalSpace
open OAI.AlgebraicGeometry.Stratification.Basic AV

/-- A complex rational point can meet countably many nonempty relative Zariski opens in an
irreducible closed subset, by applying affine avoidance in a patch of the reduced subscheme.
This is the countable choice in §3, `lem:ax-product`, of *The Abelian Zilber–Pink Conjecture*
(`03-tangent.tex`, lines 218–222). -/
theorem exists_point_mem_countable_opens
    {A : AbVar ℂ} {Z : Set A.sch.left} (hZ : IsClosed Z) (hZi : IsIrreducible Z)
    {ι : Type} [Countable ι] (U : ι → Set Z) (hU : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) : ∃ w : A.Point ℂ, ∃ hw : image w ∈ Z,
      ∀ i, (⟨image w, hw⟩ : Z) ∈ U i := by
  classical
  let D : Closeds A.sch.left := ⟨Z, hZ⟩
  let S := Over.mk (reducedClosedStructureMap A.sch.hom D)
  let j := reducedClosedSubschemeι D
  let j₀ : S ⟶ A.sch := Over.homMk j rfl
  have : LocallyOfFiniteType S.hom := reducedClosedStructureMap_locallyOfFiniteType _ _
  have hrange : Set.range j = Z :=
    (Scheme.IdealSheafData.range_subschemeι _).trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal D)
  let e : reducedClosedSubscheme D ≃ₜ Z :=
    j.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have : IrreducibleSpace Z := Subtype.irreducibleSpace hZi
  have : IrreducibleSpace (reducedClosedSubscheme D) := e.irreducibleSpace_iff.mpr inferInstance
  have : IsIntegral S.left := by
    change IsIntegral (reducedClosedSubscheme D)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨z, hz⟩ := hZi.nonempty
  obtain ⟨R, _, _, η, hη, p, _⟩ := SAV.exists_spec_patch (X := S) (e.symm ⟨z, hz⟩)
  have : IsOpenImmersion η.left := hη
  have : Nonempty (Spec (.of R)) := ⟨p⟩
  have : IsDomain R := (affine_isIntegral_iff (.of R)).mp (isIntegral_of_isOpenImmersion η.left)
  have : Algebra.FiniteType ℂ R := SAV.finiteType_patch η
  let a : PrimeSpectrum R → Z := e ∘ η.left
  have ha : Continuous a := e.continuous.comp η.left.continuous
  have hopen : IsOpen (Set.range a) := by
    change IsOpen (Set.range (e ∘ η.left))
    rw [Set.range_comp]
    exact e.isOpenMap _ η.left.isOpenEmbedding.isOpen_range
  have hnonempty : (Set.range a).Nonempty := ⟨a p, Set.mem_range_self p⟩
  have hbasic (i : ι) : ∃ r : R, r ≠ 0 ∧
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆ a ⁻¹' U i := by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := nonempty_preirreducible_inter hopen (hU i) hnonempty (hne i)
    obtain ⟨_, ⟨r, rfl⟩, hqr, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show q ∈ a ⁻¹' U i from hq) ((hU i).preimage ha)
    refine ⟨r, ?_, hsub⟩
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen 0 q).mp hqr q.asIdeal.zero_mem
  choose r hr hsub using hbasic
  obtain ⟨x, hx⟩ := exists_complex_point_avoiding r hr
  let w : A.Point ℂ := Additive.ofMul (SAV.specMap x ≫ η ≫ j₀)
  let q : PrimeSpectrum R := ⟨RingHom.ker x, RingHom.ker_isPrime x⟩
  have hq : (SAV.specMap x).left (default : PrimeSpectrum ℂ) = q := by
    rw [show (default : PrimeSpectrum ℂ) = ⟨⊥, inferInstance⟩ from Subsingleton.elim _ _]
    rfl
  have hw : image w = (a q).val := by
    change j (η.left ((SAV.specMap x).left (default : PrimeSpectrum ℂ))) = _
    rw [hq]
    rfl
  refine ⟨w, hw.symm ▸ (a q).property, fun i ↦ ?_⟩
  have he : (⟨image w, hw.symm ▸ (a q).property⟩ : Z) = a q := Subtype.ext hw
  rw [he]
  exact hsub i ((PrimeSpectrum.mem_basicOpen (r i) q).mpr (hx i))

end SectionConjecture.Phase2.AllHigh
