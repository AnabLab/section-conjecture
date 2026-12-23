import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothLocalDomains
import OAI.RingTheory.LocalAlgebra.RegularSmooth
import TauCeti.FieldTheory.FunctionField.AffineModel.Place
import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
import SectionConjecture.Curves.GenusComparison
import SectionConjecture.PartI.ConstantExtension

/-!
# Affine charts under extension of constants

For the genus comparison in Corollary 9.4 (`cor:full`), use the two affine
charts of a separating parameter. Each is a smooth affine curve, so its
scalar extension is still normal.
-/

namespace SectionConjecture.ConstantExtension

open scoped TensorProduct
open OAI.RingTheory.LocalAlgebra
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothLocalDomains.Construction

noncomputable section

variable {K E k L : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
  [Field k] [Algebra K k] [Field L]

private theorem smooth (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [IsDedekindDomain A] : Algebra.Smooth K A := by
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_of_forall fun p ↦ ?_), this⟩
  exact (regular_iff_formallySmooth K (Localization.AtPrime p.asIdeal)).mp inferInstance

omit [CharZero K] in
private theorem fraction_tower {R S : Type} [CommRing R] [CommRing S] [IsDomain R]
    [IsDomain S] [Algebra R S] [Algebra R L] [Algebra S L] [IsScalarTower R S L]
    (M : Submonoid R) [IsLocalization M S] [IsFractionRing S L]
    (hi : Function.Injective (algebraMap R S)) : IsFractionRing R L := by
  have h := IsLocalization.localization_localization_isLocalization_of_has_all_units
    M (nonZeroDivisors S) L (fun _ hx ↦ hx.mem_nonZeroDivisors)
  have he : (nonZeroDivisors S).comap (algebraMap R S) = nonZeroDivisors R := by
    ext x
    simp [mem_nonZeroDivisors_iff_ne_zero, map_eq_zero_iff _ hi]
  rwa [he] at h

variable [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

/-- The embedding of the old function field into the new one. -/
def inc (k L : Type) [Field k] [Algebra K k] [Field L] [Algebra (k ⊗[K] E) L] :
    E →+* L :=
  (algebraMap (k ⊗[K] E) L).comp Algebra.TensorProduct.includeRight.toRingHom

/-- An element integral over the extended polynomial chart belongs to the
scalar extension of any normal affine model containing the parameter. -/
theorem lift_chart (hE : IsCurveFunctionField K E) (A : Subalgebra K E)
    [IsDedekindDomain A] [Algebra.FiniteType K A] [IsFractionRing A E]
    {x : E} (hx : x ∈ A) {y : L} (hy : IsIntegral (Algebra.adjoin k {inc (K := K) k L x}) y) :
    ∃ z : k ⊗[K] A, algebraMap (k ⊗[K] E) L
      (Algebra.TensorProduct.map (AlgHom.id k k) A.val z) = y := by
  let f : k ⊗[K] A →ₐ[k] k ⊗[K] E := Algebra.TensorProduct.map (AlgHom.id k k) A.val
  have hf : Function.Injective f := TensorProduct.map_injective_of_flat_flat
    (AlgHom.id K k).toLinearMap A.val.toLinearMap Function.injective_id Subtype.val_injective
  let : Algebra (k ⊗[K] A) (k ⊗[K] E) := f.toAlgebra
  have : IsScalarTower k (k ⊗[K] A) (k ⊗[K] E) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  let : Algebra (k ⊗[K] A) L := ((algebraMap (k ⊗[K] E) L).comp f.toRingHom).toAlgebra
  have : IsScalarTower (k ⊗[K] A) (k ⊗[K] E) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k (k ⊗[K] A) L := IsScalarTower.to₁₂₄ k (k ⊗[K] A) (k ⊗[K] E) L
  have := tensor_domain k hE
  have : IsDomain (k ⊗[K] A) := hf.isDomain f.toRingHom
  have hloc := IsLocalization.tensorProduct_tensorProduct_right K k (nonZeroDivisors A) E
    (by ext a; rfl)
  have : IsFractionRing (k ⊗[K] A) L := fraction_tower
    ((nonZeroDivisors A).map (Algebra.TensorProduct.includeRight (R := K) (A := k))) hf
  have := smooth (K := K) A
  have := smooth_field_domain_isIntegrallyClosed k (k ⊗[K] A)
  let g := IsScalarTower.toAlgHom k (k ⊗[K] A) L
  have hle : Algebra.adjoin k {inc (K := K) k L x} ≤ g.range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨1 ⊗ₜ[K] (⟨x, hx⟩ : A), rfl⟩)
  let r := (Algebra.adjoin k {inc (K := K) k L x}).val
  let e := AlgEquiv.ofInjective g (IsFractionRing.injective _ _)
  let h := e.symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have he : (algebraMap (k ⊗[K] A) L).comp h.toRingHom = (RingHom.id L).comp r.toRingHom := by
    ext z
    exact congrArg Subtype.val (e.apply_symm_apply (Subalgebra.inclusion hle z))
  exact IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.map_of_comp_eq _ _ he hy)

open TauCeti
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

/-- The affine part on which x has no poles. -/
def chart (K : Type) [Field K] [Algebra K E] (x : E) : Subalgebra K E :=
  (integralClosure (Algebra.adjoin K {x}) E).restrictScalars K

omit [CharZero K] in
/-- The pole bound by n times the polar divisor of x is exactly regularity
of z and z / xⁿ on the two charts of the parameter. -/
theorem mem_poles (h : TauCeti.IsFunctionField K E) (x : Eˣ) (n : ℕ) (z : E) :
    z ∈ riemannRochSpace (n • TauCeti.Divisor.poles h x) ↔
      z ∈ chart K (x : E) ∧ z / (x : E) ^ n ∈ chart K (x : E)⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [mem_riemannRochSpace_iff_neg_le_ord hz, chart, chart,
    restrictScalars_integralClosure_eq_holomorphyRing h,
    restrictScalars_integralClosure_eq_holomorphyRing h,
    mem_holomorphyRing_iff, mem_holomorphyRing_iff, ← forall_and]
  apply forall_congr'
  intro P
  change _ ↔ ((∀ a ∈ Algebra.adjoin K {(x : E)}, a ∈ P.integers) → _) ∧
    ((∀ a ∈ Algebra.adjoin K {(x : E)⁻¹}, a ∈ P.integers) → _)
  rw [P.adjoin_le_integers_iff, P.adjoin_le_integers_iff]
  simp only [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul, TauCeti.Divisor.coeff_poles,
    TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_inv,
    P.ord_div hz (pow_ne_zero _ x.ne_zero), TauCeti.Place.ord_pow]
  rcases lt_trichotomy 0 (P.ord (x : E)) with hs | hs | hs
  · rw [sup_eq_right.mpr (neg_nonpos.mpr hs.le), mul_zero]
    omega
  · rw [← hs, mul_zero, neg_zero, sup_idem, mul_zero]
    omega
  · rw [sup_eq_left.mpr (neg_nonneg.mpr hs.le), mul_neg]
    omega

/-- Lift a function on the new chart to the tensor product of the old one.
Separability in characteristic zero ensures the normalization is finite. -/
theorem lift_regular (hE : IsCurveFunctionField K E) {x : E} (hx : Transcendental K x)
    {y : L} (hy : y ∈ chart k (inc (K := K) k L x)) :
    ∃ z : k ⊗[K] (chart K x), algebraMap (k ⊗[K] E) L
      (Algebra.TensorProduct.map (AlgHom.id k k) (chart K x).val z) = y := by
  have : Algebra.EssFiniteType K E := IntermediateField.fg_top_iff.mp hE.fg
  have h : TauCeti.IsFunctionField K E := isFunctionField_iff_trdeg_eq_one.mpr hE.trdeg_eq_one
  have : FiniteDimensional K⟮x⟯ E := h.finiteDimensional_adjoin hx
  have : IsPrincipalIdealRing (Algebra.adjoin K {x}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental K x hx).surjective
  have : IsDedekindDomain (chart K x) :=
    integralClosure.isDedekindDomain (Algebra.adjoin K {x}) K⟮x⟯ E
  have : IsFractionRing (chart K x) E :=
    integralClosure.isFractionRing_of_finite_extension K⟮x⟯ E
  let R := Algebra.adjoin K {x}
  have : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : Module.Finite R (integralClosure R E) :=
    IsIntegralClosure.finite R K⟮x⟯ E (integralClosure R E)
  have : Algebra.FiniteType K (chart K x) :=
    Algebra.FiniteType.trans (R := K) (S := R) (A := integralClosure R E)
      inferInstance inferInstance
  exact lift_chart hE (chart K x)
    ((integralClosure (Algebra.adjoin K {x}) E).algebraMap_mem
      ⟨x, Algebra.self_mem_adjoin_singleton K x⟩) hy

omit [CharZero K] [IsFractionRing (k ⊗[K] E) L] in
/-- Regular functions pull back to regular functions on the new chart. -/
theorem inc_regular {x y : E} (hy : y ∈ chart K x) :
    inc (K := K) k L y ∈ chart k (inc (K := K) k L x) := by
  let j := inc (K := K) (E := E) k L
  let A := Algebra.adjoin k {j x}
  have hj (a : K) : j (algebraMap K E a) = algebraMap k L (algebraMap K k a) := by
    change algebraMap (k ⊗[K] E) L (1 ⊗ₜ[K] algebraMap K E a) = _
    rw [IsScalarTower.algebraMap_apply k (k ⊗[K] E) L,
      ← IsScalarTower.algebraMap_apply K k (k ⊗[K] E)]
    exact congrArg (algebraMap (k ⊗[K] E) L)
      ((Algebra.TensorProduct.includeRight : E →ₐ[K] k ⊗[K] E).commutes a)
  have hsub : ∀ a ∈ Algebra.adjoin K {x}, j a ∈ A := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rw [Set.mem_singleton_iff.mp ha]
      exact Algebra.self_mem_adjoin_singleton k (j x)
    | algebraMap a => rw [hj]; exact A.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact A.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact A.mul_mem ha hb
  let g := (j.comp (algebraMap (Algebra.adjoin K {x}) E)).codRestrict A.toSubring
    (fun z ↦ hsub z z.property)
  exact IsIntegral.map_of_comp_eq g j rfl (show IsIntegral (Algebra.adjoin K {x}) y from hy)

end
end SectionConjecture.ConstantExtension
