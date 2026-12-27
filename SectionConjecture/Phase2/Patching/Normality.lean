import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import SectionConjecture.PartI.ConstantExtension
import SectionConjecture.Phase2.Patching.Regular
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Integral functions on a base change of a cover

Let `D / K` be the function field of a curve, `C ⊇ K` a field extension and `N / D` a finite étale
algebra. A function on the base change of the cover `N` to `C` that is integral over the functions
regular on an affine curve is a finite sum `∑ c ⊗ n`. So it can be evaluated at a point of `N` with
values in a field containing `C`. This is used to evaluate the patched cover of §3
(`prop:patching`) of *The p-adic section conjecture* at the exterior points.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct IntermediateField IntermediateField.algebraAdjoinAdjoin Polynomial

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {K : Type} [Field K] [CharZero K] {D : Type} [Field D] [Algebra K D]

omit [CharZero K] in
/-- If the ring `A` stays normal after base change, so does its fraction field. -/
theorem isIntegrallyClosed_tensor_fractionField (C : Type) [Field C] [Algebra K C] {A L : Type}
    [CommRing A] [IsDomain A] [Algebra K A] [Field L] [Algebra K L] [Algebra A L]
    [IsScalarTower K A L] [IsFractionRing A L] [IsDomain (C ⊗[K] A)]
    [IsIntegrallyClosed (C ⊗[K] A)] : IsIntegrallyClosed (C ⊗[K] L) := by
  have h0 : Algebra.algebraMapSubmonoid (C ⊗[K] A) (nonZeroDivisors A) ≤
      nonZeroDivisors (C ⊗[K] A) := by
    refine Submonoid.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero ha ?_
    exact Algebra.TensorProduct.includeRight_injective (R := K) (A := C) (B := A)
      (algebraMap K C).injective (h0.trans (map_zero _).symm)
  have : IsIntegrallyClosed ((C ⊗[K] A) ⊗[A] L) :=
    isIntegrallyClosed_of_isLocalization _
      (Algebra.algebraMapSubmonoid (C ⊗[K] A) (nonZeroDivisors A)) h0
  exact IsIntegrallyClosed.of_equiv (R := (C ⊗[K] A) ⊗[A] L)
    (Algebra.IsPushout.cancelBaseChangeAlg K C A (C ⊗[K] A) L).toRingEquiv

omit [CharZero K] in
/-- Normality of a base change passes to étale algebras. -/
theorem isIntegrallyClosed_tensor_of_etale (C : Type) [Field C] [Algebra K C] {L D : Type}
    [CommRing L] [Algebra K L] [CommRing D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]
    [Algebra.Etale L D] [IsDomain (C ⊗[K] L)] [IsIntegrallyClosed (C ⊗[K] L)] :
    IsIntegrallyClosed (C ⊗[K] D) := by
  have : IsIntegrallyClosed ((C ⊗[K] L) ⊗[L] D) :=
    OAI.NumberTheory.Transcendence.Shared.isIntegrallyClosed_of_smooth (C ⊗[K] L) _
  exact IsIntegrallyClosed.of_equiv (R := (C ⊗[K] L) ⊗[L] D)
    (Algebra.IsPushout.cancelBaseChangeAlg K C L (C ⊗[K] L) D).toRingEquiv

/-- The base change of the function field of a curve has a normal tensor product. -/
theorem isIntegrallyClosed_tensor (hD : IsCurveFunctionField K D) (C : Type) [Field C]
    [Algebra K C] : IsIntegrallyClosed (C ⊗[K] D) := by
  obtain ⟨t, ht, hfin⟩ := hD.isFunctionField.exists_finite
  have h1 : IsIntegrallyClosed (C ⊗[K] K⟮t⟯) := by
    let e : (C ⊗[K] Algebra.adjoin K {t}) ≃ₐ[K] C[X] :=
      (Algebra.TensorProduct.congr AlgEquiv.refl
        (Polynomial.algEquivOfTranscendental K t ht).symm).trans (polyEquivTensor K C).symm
    have : IsDomain (C ⊗[K] Algebra.adjoin K {t}) := e.injective.isDomain e.toRingHom
    have : IsIntegrallyClosed (C ⊗[K] Algebra.adjoin K {t}) :=
      IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
    exact isIntegrallyClosed_tensor_fractionField C (A := Algebra.adjoin K {t}) (L := K⟮t⟯)
  have : CharZero K⟮t⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮t⟯).injective
  have h2 : Algebra.FormallyEtale K⟮t⟯ D := .of_isSeparable _ _
  have h3 : Algebra.FinitePresentation K⟮t⟯ D :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have h4 : Algebra.Etale K⟮t⟯ D := ⟨h2, h3⟩
  have h5 : IsDomain (C ⊗[K] K⟮t⟯) := by
    have := ConstantExtension.tensor_domain C hD
    have h6 : Function.Injective (Algebra.TensorProduct.map (AlgHom.id K C) (K⟮t⟯).val) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := C) (K⟮t⟯).val.toLinearMap
        Subtype.val_injective
    exact h6.isDomain (Algebra.TensorProduct.map (AlgHom.id K C) (K⟮t⟯).val).toRingHom
  exact isIntegrallyClosed_tensor_of_etale C (L := K⟮t⟯)

/-- Elements of an étale base change that are integral over a normal ring are defined over it. -/
theorem exists_eq_of_isIntegral {T D M N : Type} [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
    [Field D] [Field M] [CommRing N] [Algebra T M] [IsFractionRing T M] [Algebra D T] [Algebra D M]
    [IsScalarTower D T M] [Algebra D N] [Algebra.Etale D N] {x : M ⊗[D] N} (hx : IsIntegral T x) :
    ∃ y : T ⊗[D] N, Algebra.TensorProduct.map (IsScalarTower.toAlgHom D T M) (AlgHom.id D N) y =
      x := by
  have :=
    OAI.NumberTheory.Transcendence.Shared.isIntegrallyClosedIn_baseChange_of_smooth T (T ⊗[D] N) M
  let e : M ⊗[T] (T ⊗[D] N) ≃ₐ[M] M ⊗[D] N := Algebra.TensorProduct.cancelBaseChange D T M M N
  let e' : (T ⊗[D] N) ⊗[T] M ≃ₐ[T] M ⊗[D] N := (Algebra.TensorProduct.comm T (T ⊗[D] N) M).trans
    (e.restrictScalars T)
  have h1 : IsIntegral (T ⊗[D] N) (e'.symm x) := (hx.map e'.symm).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h1
  refine ⟨y, ?_⟩
  rw [← e'.apply_symm_apply x, ← hy]
  clear hy
  change _ = e (1 ⊗ₜ y)
  induction y with
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
  | tmul a b => simp [e, Algebra.smul_def]

/-- A homomorphism whose values lift along an injective one factors through it. -/
theorem exists_ringHom_lift {R T M : Type} [CommRing R] [CommRing T] [CommRing M] {g : T →+* M}
    (hg : Function.Injective g) (f : R →+* M) (h : ∀ r, ∃ t, g t = f r) :
    ∃ i : R →+* T, ∀ r, g (i r) = f r := by
  choose i hi using h
  exact ⟨{ toFun := i
           map_zero' := hg (by rw [hi, map_zero, map_zero])
           map_one' := hg (by rw [hi, map_one, map_one])
           map_add' := fun x y ↦ hg (by rw [hi, map_add, map_add, hi, hi])
           map_mul' := fun x y ↦ hg (by rw [hi, map_mul, map_mul, hi, hi]) }, hi⟩

/-- **Evaluation of integral functions.** Let `M` be the fraction field of `C ⊗ D`. A pair of
homomorphisms from `C` and `N` to a ring `H` that agree on `K` extends to the functions on the cover
`M ⊗ N` that are integral over the functions regular for `h ≠ ∞`. -/
theorem exists_evaluation (hD : IsCurveFunctionField K D) {C M N N' H : Type} [Field C]
    [Algebra K C] [Field M] [Algebra C M] [Algebra K M] [Algebra D M] [IsScalarTower K C M]
    [IsScalarTower K D M] [Algebra (C ⊗[K] D) M] [IsFractionRing (C ⊗[K] D) M]
    [IsScalarTower C (C ⊗[K] D) M] [IsScalarTower D (C ⊗[K] D) M] [CommRing N] [Algebra D N]
    [Algebra.Etale D N] [CommRing N'] [Algebra M N'] (e : M ⊗[D] N ≃ₐ[M] N') [CommRing H]
    (fC : C →+* H) (fN : N →+* H)
    (hf : ∀ c : K, fC (algebraMap K C c) = fN (algebraMap D N (algebraMap K D c)))
    {h : D} {h' : M} (hh : h' = algebraMap D M h) :
    ∃ Θ : integralClosure (regularRing C {h'}) N' →+* H,
      (∀ (s : integralClosure (regularRing C {h'}) N') (n : N),
        (s : N') = e (1 ⊗ₜ n) → Θ s = fN n) ∧
      ∀ (s : integralClosure (regularRing C {h'}) N') (c : C),
        (s : N') = algebraMap M N' (algebraMap C M c) → Θ s = fC c := by
  subst hh
  have := ConstantExtension.tensor_domain C hD
  have := isIntegrallyClosed_tensor hD C
  let j : (C ⊗[K] D) ⊗[D] N →ₐ[D] M ⊗[D] N :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom D (C ⊗[K] D) M) (AlgHom.id D N)
  have hj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := N)
      (IsScalarTower.toAlgHom D (C ⊗[K] D) M).toLinearMap
      (IsFractionRing.injective (C ⊗[K] D) M)
  -- Evaluation on `C ⊗ N`.
  let : Algebra K H := (fC.comp (algebraMap K C)).toAlgebra
  let : Algebra D H := (fN.comp (algebraMap D N)).toAlgebra
  let aC : C →ₐ[K] H := { fC with commutes' := fun _ ↦ rfl }
  let aD : D →ₐ[K] H := { fN.comp (algebraMap D N) with commutes' := fun c ↦ (hf c).symm }
  let aT : C ⊗[K] D →ₐ[K] H := Algebra.TensorProduct.lift aC aD fun _ _ ↦ Commute.all _ _
  let aT' : C ⊗[K] D →ₐ[D] H :=
    { aT.toRingHom with
      commutes' := fun d ↦ by
        change aT (1 ⊗ₜ d) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        rfl }
  let aN : N →ₐ[D] H := { fN with commutes' := fun _ ↦ rfl }
  let ψ : (C ⊗[K] D) ⊗[D] N →ₐ[D] H :=
    Algebra.TensorProduct.lift aT' aN fun _ _ ↦ Commute.all _ _
  have hψN (n : N) : ψ (1 ⊗ₜ n) = fN n := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hψC (c : C) : ψ ((c ⊗ₜ 1) ⊗ₜ 1) = fC c := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    change aT (c ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  -- Integral functions come from `C ⊗ N`.
  let S := integralClosure (regularRing C {algebraMap D M h}) N'
  have hreg (r : M) (hr : r ∈ regularRing C {algebraMap D M h}) :
      ∃ t : C ⊗[K] D, algebraMap (C ⊗[K] D) M t = r := by
    refine IsIntegrallyClosed.isIntegral_iff.mp ?_
    have hle (y : M) (hy : y ∈ Algebra.adjoin C {algebraMap D M h}) :
        y ∈ (algebraMap (C ⊗[K] D) M).range := by
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        cases Set.mem_singleton_iff.mp hy
        exact ⟨algebraMap D _ h, (IsScalarTower.algebraMap_apply D (C ⊗[K] D) M h).symm⟩
      | algebraMap c =>
        exact ⟨algebraMap C _ c, (IsScalarTower.algebraMap_apply C (C ⊗[K] D) M c).symm⟩
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    obtain ⟨i, hi⟩ := exists_ringHom_lift (IsFractionRing.injective (C ⊗[K] D) M)
      (algebraMap (Algebra.adjoin C {algebraMap D M h}) M) fun y ↦ hle y y.2
    exact IsIntegral.map_of_comp_eq i (RingHom.id M) (RingHom.ext hi)
      (show IsIntegral (Algebra.adjoin C {algebraMap D M h}) r from hr)
  obtain ⟨i, hi⟩ := exists_ringHom_lift (IsFractionRing.injective (C ⊗[K] D) M)
    (algebraMap (regularRing C {algebraMap D M h}) M) fun y ↦ hreg y y.2
  have hS (s : S) : ∃ t : (C ⊗[K] D) ⊗[D] N, e (j t) = s := by
    obtain ⟨t, ht⟩ := exists_eq_of_isIntegral (T := C ⊗[K] D) (x := e.symm (s : N'))
      (IsIntegral.map_of_comp_eq i e.symm.toRingEquiv.toRingHom (RingHom.ext fun y ↦ by
        change algebraMap (C ⊗[K] D) (M ⊗[D] N) (i y) = e.symm (algebraMap M N' y)
        rw [e.symm.commutes, IsScalarTower.algebraMap_apply (C ⊗[K] D) M (M ⊗[D] N), hi]
        rfl) s.2)
    exact ⟨t, by rw [← e.apply_symm_apply (s : N'), ← ht]⟩
  let J : (C ⊗[K] D) ⊗[D] N →+* N' := e.toRingEquiv.toRingHom.comp j.toRingHom
  have hJ : Function.Injective J := e.injective.comp hj
  obtain ⟨q, hq⟩ := exists_ringHom_lift hJ (algebraMap S N') hS
  have hΘ (s : S) (t : (C ⊗[K] D) ⊗[D] N) (hst : (s : N') = J t) : ψ (q s) = ψ t :=
    congrArg ψ (hJ ((hq s).trans hst))
  refine ⟨ψ.toRingHom.comp q, fun s n hn ↦ ?_, fun s c hc ↦ ?_⟩
  · refine (hΘ s (1 ⊗ₜ n) ?_).trans (hψN n)
    rw [hn]
    change _ = e (j (1 ⊗ₜ n))
    simp [j]
  · refine (hΘ s ((c ⊗ₜ 1) ⊗ₜ 1) ?_).trans (hψC c)
    rw [hc]
    change _ = e (j ((c ⊗ₜ 1) ⊗ₜ 1))
    rw [← e.commutes]
    congr 1
    simp only [j, Algebra.TensorProduct.map_tmul, map_one]
    exact congrArg (· ⊗ₜ[D] (1 : N)) (IsScalarTower.algebraMap_apply C (C ⊗[K] D) M c)

end SectionConjecture.Phase2
