import SectionConjecture.PartI.ConstantCharts
import Mathlib.RingTheory.Etale.Kaehler
import SectionConjecture.PartI.ConstantGenus
import SectionConjecture.Curves.TauCetiPlaces
import SectionConjecture.PartI.PointSectionSurj
import SectionConjecture.Standard.CurveAutDescent.RegularDerivations

/-!
# Automorphisms preserve differentiation in the new constants
-/

noncomputable section

/-! ## Derivations of the constant field on a curve -/

open scoped TensorProduct nonZeroDivisors
open SectionConjecture.ConstantExtension

namespace SectionConjecture.Standard.CurveAutDescent

variable {K Ω F M : Type} [Field K] [Field Ω] [Algebra K Ω] [Field F] [Algebra K F]

/-- Differentiate the first factor, treating the old function field as constants. -/
def tensorDeriv (F : Type) [Field F] [Algebra K F] (D : Derivation K Ω Ω) :
    Derivation K (Ω ⊗[K] F) (Ω ⊗[K] F) := by
  refine Derivation.mk' (D.toLinearMap.rTensor F) ?_
  intro x y
  induction x using TensorProduct.inductionOn with

  | add x z hx hz => simp only [add_mul, map_add, hx, hz, add_smul, smul_add]; abel
  | tmul a b =>
    induction y using TensorProduct.inductionOn with

    | add x z hx hz => simp only [mul_add, map_add, hx, hz, add_smul, smul_add]; abel
    | tmul c d =>
      simp only [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.rTensor_tmul, Derivation.coeFn_coe, Derivation.leibniz, TensorProduct.add_tmul]
      rw [mul_comm d b]

private theorem extend_fraction {A B : Type} [CommRing A] [Algebra K A] [Field B]
    [Algebra K B] [Algebra A B] [IsScalarTower K A B] [IsFractionRing A B]
    (D : Derivation K A A) :
    ∃ d : Derivation K B B, ∀ x : A, d (algebraMap A B x) = algebraMap A B (D x) := by
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let f := (Algebra.linearMap A B).comp D.liftKaehlerDifferential
  let e := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B).symm
  refine ⟨((f.liftBaseChange B).comp e.toLinearMap).compDer (KaehlerDifferential.D K B), fun x ↦ ?_⟩
  change f.liftBaseChange B (e (KaehlerDifferential.D K B (algebraMap A B x))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  simp [f]

/-- A derivation of the new constants extends to the new function field, killing the old one. -/
theorem exists_constant_deriv (K F M : Type) [Field K] [Field F] [Algebra K F] [Algebra K Ω]
    [Field M] [Algebra Ω M] [Algebra (Ω ⊗[K] F) M] [IsScalarTower Ω (Ω ⊗[K] F) M]
    [IsFractionRing (Ω ⊗[K] F) M] [Algebra K M] [IsScalarTower K Ω M]
    (D : Derivation K Ω Ω) :
    ∃ d : Derivation K M M, (∀ a, d (algebraMap Ω M a) = algebraMap Ω M (D a)) ∧
      (∀ x : F, d (inc (K := K) Ω M x) = 0) := by
  have : IsScalarTower K (Ω ⊗[K] F) M :=
    IsScalarTower.to₁₃₄ K Ω (Ω ⊗[K] F) M
  obtain ⟨d, hd⟩ := extend_fraction (B := M) (tensorDeriv F D)
  refine ⟨d, fun a ↦ ?_, fun x ↦ ?_⟩
  · rw [IsScalarTower.algebraMap_apply Ω (Ω ⊗[K] F) M, hd,
      IsScalarTower.algebraMap_apply Ω (Ω ⊗[K] F) M]
    rfl
  · change d (algebraMap (Ω ⊗[K] F) M ((1 : Ω) ⊗ₜ[K] x)) = 0
    rw [hd]
    change algebraMap (Ω ⊗[K] F) M ((D.toLinearMap.rTensor F) ((1 : Ω) ⊗ₜ[K] x)) = _
    simp

end SectionConjecture.Standard.CurveAutDescent

/-! ## Coefficient derivations preserve every local ring -/

open scoped TensorProduct IntermediateField IntermediateField.algebraAdjoinAdjoin
open SectionConjecture.ConstantExtension

namespace SectionConjecture.Standard.CurveAutDescent

variable {K Ω F M : Type} [Field K] [Field Ω] [Algebra K Ω] [Field F] [Algebra K F]
  [Field M] [Algebra Ω M] [Algebra K M]

omit [Algebra K Ω] in
private theorem deriv_on_localization {R : Type} [CommRing R] [Algebra R M]
    [IsFractionRing R M] [IsDedekindDomain R] (P : TauCeti.Place Ω M) (d : Derivation K M M)
    (hR : ∀ a : R, algebraMap R M a ∈ P.integers)
    (hd : ∀ a : R, d (algebraMap R M a) ∈ P.integers) :
    ∀ x : M, x ∈ P.integers → d x ∈ P.integers := by
  intro x hx
  rw [← P.valuationSubringAtPrime_eq_integers hR] at hx
  obtain ⟨a, s, hs, rfl⟩ := hx
  have hi : (algebraMap R M s)⁻¹ ∈ P.integers := by
    rw [← P.valuationSubringAtPrime_eq_integers hR]
    exact ⟨1, s, hs, by simp⟩
  change d (algebraMap R M a * (algebraMap R M s)⁻¹) ∈ _
  rw [d.leibniz, d.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact P.integers.add_mem _ _
    (P.integers.mul_mem _ _ (hR _) (P.integers.mul_mem _ _ (P.integers.neg_mem _
      (P.integers.pow_mem hi 2)) (hd _)))
    (P.integers.mul_mem _ _ hi (hd _))

variable [Algebra (Ω ⊗[K] F) M] [IsScalarTower Ω (Ω ⊗[K] F) M]
  [IsFractionRing (Ω ⊗[K] F) M] [CharZero K] [CharZero Ω]

omit [CharZero Ω] in
private theorem deriv_on_chart (hF : IsCurveFunctionField K F) (D : Derivation K Ω Ω)
    (d : Derivation K M M) (hD : ∀ a, d (algebraMap Ω M a) = algebraMap Ω M (D a))
    (hd : ∀ x : F, d (inc (K := K) Ω M x) = 0)
    {t : F} (ht : Transcendental K t) {y : M}
    (hy : y ∈ chart Ω (inc (K := K) Ω M t)) :
    d y ∈ chart Ω (inc (K := K) Ω M t) := by
  obtain ⟨z, rfl⟩ := lift_regular hF ht hy
  clear hy
  let A := chart Ω (inc (K := K) Ω M t)
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => rw [map_add, map_add, map_add]; exact A.add_mem hz hw
  | tmul b x =>
    rw [Algebra.TensorProduct.map_tmul]
    change d (algebraMap (Ω ⊗[K] F) M (b ⊗ₜ[K] (x : F))) ∈ A
    have e : algebraMap (Ω ⊗[K] F) M (b ⊗ₜ[K] (x : F)) =
        algebraMap Ω M b * inc (K := K) Ω M (x : F) := by
      rw [IsScalarTower.algebraMap_apply Ω (Ω ⊗[K] F) M]
      change _ = algebraMap (Ω ⊗[K] F) M (b ⊗ₜ[K] (1 : F)) *
        algebraMap (Ω ⊗[K] F) M ((1 : Ω) ⊗ₜ[K] (x : F))
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e, d.leibniz, hd, smul_zero, zero_add, hD, smul_eq_mul]
    exact A.mul_mem (inc_regular x.property) (A.algebraMap_mem _)

/-- Differentiating the coefficients of a rational function regular at a given place
preserves regularity there. Use a constant chart containing the place, then localize. -/
theorem deriv_preserves_integers (hF : IsCurveFunctionField K F)
    (hM : IsCurveFunctionField Ω M) (D : Derivation K Ω Ω)
    (d : Derivation K M M) (hD : ∀ a, d (algebraMap Ω M a) = algebraMap Ω M (D a))
    (hd : ∀ x : F, d (inc (K := K) Ω M x) = 0) (P : TauCeti.Place Ω M) :
    ∀ x : M, x ∈ P.integers → d x ∈ P.integers := by
  have : Algebra.Transcendental K F :=
    trdeg_ne_zero_iff.mp (by rw [hF.trdeg_eq_one]; exact one_ne_zero)
  obtain ⟨u, hu⟩ := Algebra.Transcendental.transcendental (R := K) (A := F)
  obtain ⟨t, ht, hP⟩ : ∃ t : F, Transcendental K t ∧ inc (K := K) Ω M t ∈ P.integers := by
    rcases P.integers.mem_or_inv_mem (inc (K := K) Ω M u) with h | h
    · exact ⟨u, hu, h⟩
    · refine ⟨u⁻¹, fun he ↦ hu ?_, by rwa [map_inv₀]⟩
      have hh := (algebraicClosure K F).inv_mem (mem_algebraicClosure_iff.mpr he)
      rw [inv_inv] at hh
      exact mem_algebraicClosure_iff.mp hh
  let x := inc (K := K) Ω M t
  have hx : Transcendental Ω x := inc_transcendental hM ht
  have : Algebra.EssFiniteType Ω M := IntermediateField.fg_top_iff.mp hM.fg
  have h : TauCeti.IsFunctionField Ω M := TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hM.trdeg_eq_one
  have : FiniteDimensional Ω⟮x⟯ M := h.finiteDimensional_adjoin hx
  have : IsPrincipalIdealRing (Algebra.adjoin Ω {x}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental Ω x hx).surjective
  have : IsDedekindDomain (chart Ω x) :=
    integralClosure.isDedekindDomain (Algebra.adjoin Ω {x}) Ω⟮x⟯ M
  have : IsFractionRing (chart Ω x) M :=
    integralClosure.isFractionRing_of_finite_extension Ω⟮x⟯ M
  have hs : ∀ z ∈ chart Ω x, z ∈ P.integers := fun z hz ↦
    P.mem_integers_of_isIntegral_adjoin hP ((mem_integralClosure_iff _ _).mp hz)
  exact deriv_on_localization (R := chart Ω x) P d (fun a ↦ hs a a.property) fun a ↦
    hs _ (deriv_on_chart hF D d hD hd ht a.property)

end SectionConjecture.Standard.CurveAutDescent

/-! ## Automorphisms commute with differentiation of coefficients -/

open scoped TensorProduct
open SectionConjecture.ConstantExtension

namespace SectionConjecture.Standard.CurveAutDescent

variable {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra Ω M] [Algebra K M]

private theorem mem_transport (P : Place Ω M) (σ : M ≃ₐ[Ω] M) (x : M) :
    σ x ∈ (Place.tauCetiEquiv σ P).integers ↔ x ∈ P.valuationSubring := by
  rw [TauCeti.Place.mem_integers_iff_ord_nonneg, Place.ord_tauCetiEquiv,
    Place.mem_valuationSubring_iff]
  exact ⟨Or.inr, fun h ↦ h.elim (fun h0 ↦ by simp [h0, P.ord_zero]) id⟩

/-- Subtracting the coefficient derivation from its conjugate gives a derivation over
the new constant field. Both act in the same way on constants. -/
def conjugateDifference (d : Derivation K M M)
    (σ : M ≃ₐ[Ω] M) (h : ∀ a, σ.symm (d (algebraMap Ω M a)) = d (algebraMap Ω M a)) :
    Derivation Ω M M := by
  let f : M →ₗ[Ω] M :=
    { toFun := fun x ↦ σ.symm (d (σ x)) - d x
      map_add' := by intro x y; simp only [map_add]; abel
      map_smul' := by
        intro a x
        change σ.symm (d (σ (a • x))) - d (a • x) = a • (σ.symm (d (σ x)) - d x)
        rw [Algebra.smul_def a x, Algebra.smul_def a (_ - _)]
        simp only [map_mul, AlgEquiv.commutes, d.leibniz, smul_eq_mul, map_add,
          AlgEquiv.symm_apply_apply, h]
        ring }
  refine Derivation.mk' f ?_
  intro x y
  change σ.symm (d (σ (x * y))) - d (x * y) =
    x * (σ.symm (d (σ y)) - d y) + y * (σ.symm (d (σ x)) - d x)
  simp only [map_mul, d.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]
  ring

variable [CharZero K] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω]
  {F : Type} [Field F] [Algebra K F] [Algebra (Ω ⊗[K] F) M]
  [IsScalarTower Ω (Ω ⊗[K] F) M] [IsFractionRing (Ω ⊗[K] F) M]

/-- In genus at least two the difference has no poles and so is zero by Riemann–Hurwitz. -/
theorem deriv_commutes (hF : IsCurveFunctionField K F) (hM : IsCurveFunctionField Ω M)
    (hg : 2 ≤ TauCeti.genus K F) (σ : M ≃ₐ[Ω] M) (D : Derivation K Ω Ω)
    (d : Derivation K M M) (hD : ∀ a, d (algebraMap Ω M a) = algebraMap Ω M (D a))
    (hd : ∀ x : F, d (inc (K := K) Ω M x) = 0) (x : M) :
    d (σ x) = σ (d x) := by
  have hc : ∀ a, σ.symm (d (algebraMap Ω M a)) = d (algebraMap Ω M a) := by
    intro a
    rw [hD, AlgEquiv.commutes]
  have hg' : 2 ≤ TauCeti.genus Ω M := by
    rwa [← genus_eq_tauCeti, ConstantExtension.genus_eq hF hM, genus_eq_tauCeti]
  have hz : conjugateDifference d σ hc = 0 := by
    apply derivation_eq_zero_of_preserves_places hM hg'
    intro P y hy
    change σ.symm (d (σ y)) - d y ∈ P.valuationSubring
    apply sub_mem
    · rw [← mem_transport P σ, AlgEquiv.apply_symm_apply]
      exact deriv_preserves_integers hF hM D d hD hd _ _ ((mem_transport P σ y).mpr hy)
    · have hp := deriv_preserves_integers hF hM D d hD hd _ _
        ((mem_transport P (AlgEquiv.refl : M ≃ₐ[Ω] M) y).mpr hy)
      exact (mem_transport P (AlgEquiv.refl : M ≃ₐ[Ω] M) (d y)).mp hp
  have he : σ.symm (d (σ x)) - d x = 0 := DFunLike.congr_fun hz x
  exact σ.symm_apply_eq.mp (sub_eq_zero.mp he)

end SectionConjecture.Standard.CurveAutDescent
