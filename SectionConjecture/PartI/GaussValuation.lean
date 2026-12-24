import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Bezout
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal

/-!
# Local rings of smooth algebras over a valuation ring (#1031)

Let `R` be a valuation ring and `S` a smooth `R`-algebra. At a prime `q` of `S` that is minimal
over `𝔪_R S`, the local ring `S_q` is a valuation ring. On a standard étale chart
`R[x_1, …, x_n] → S_f` the prime `q` lies over the Gauss prime `𝔪_R R[x_1, …, x_n]`, and `S_q` is
normal with fraction field algebraic over `R[x_1, …, x_n]`.

This file contains the commutative algebra.
* `mem_or_inv_mem_of_aeval_eq_zero` (Kaplansky): in a normal local domain `A`, a root `u` of a
  polynomial over `A` with a unit coefficient lies in `A`, or `u⁻¹` does.
* `valuationRing_of_forall_exists_isUnit_coeff`: so a normal local domain is a valuation ring if
  every element of its fraction field is such a root.
* `exists_eq_C_C_mul_coeff_coeff_eq_one`: the Gauss content of a polynomial over
  `R[x_1, …, x_n]`.
-/

noncomputable section

open Polynomial IsLocalRing

namespace SectionConjecture.GaussValuation

section Kaplansky

variable {A L : Type*} [CommRing A] [Field L] [Algebra A L]

/-- One step of Kaplansky's argument: if `lc • u = β` with `β ∈ A`, then
`p - lc X^d + β X^{d-1}` still has `u` as a root. -/
private lemma aeval_step (p : A[X]) (u : L) (β : A) (hd : 1 ≤ p.natDegree)
    (hβ : algebraMap A L β = algebraMap A L p.leadingCoeff * u) (hu : aeval u p = 0) :
    aeval u (p - C p.leadingCoeff * X ^ p.natDegree + C β * X ^ (p.natDegree - 1)) = 0 := by
  obtain ⟨d, hd'⟩ : ∃ d, p.natDegree = d + 1 := ⟨p.natDegree - 1, by omega⟩
  simp only [map_add, map_sub, map_mul, aeval_C, aeval_X_pow, hu, hβ, hd', Nat.add_sub_cancel]
  ring

private lemma coeff_step (p : A[X]) (β : A) (i : ℕ) :
    (p - C p.leadingCoeff * X ^ p.natDegree + C β * X ^ (p.natDegree - 1)).coeff i =
      p.coeff i - (if i = p.natDegree then p.leadingCoeff else 0) +
        (if i = p.natDegree - 1 then β else 0) := by
  simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow]

variable [IsLocalRing A] [IsIntegrallyClosed A] [IsFractionRing A L]

/-- **Kaplansky's lemma.** Let `A` be a normal local domain with fraction field `L`, and `u ∈ L` a
root of a polynomial over `A` that has a unit coefficient. Then `u ∈ A` or `u⁻¹ ∈ A`. -/
theorem mem_or_inv_mem_of_aeval_eq_zero (p : A[X]) (hp : ∃ i, IsUnit (p.coeff i)) (u : L)
    (hu : aeval u p = 0) :
    IsLocalization.IsInteger A u ∨ IsLocalization.IsInteger A u⁻¹ := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
  obtain ⟨j, hj⟩ := hp
  by_cases hlc : IsUnit p.leadingCoeff
  · left
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_leadingCoeff_smul p u hu)
    refine ⟨hlc.unit⁻¹ * a, ?_⟩
    rw [map_mul, ha, Algebra.smul_def, ← mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one,
      one_mul]
  have hjd : j < p.natDegree := by
    rcases lt_trichotomy j p.natDegree with hj' | rfl | hj'
    · exact hj'
    · exact absurd hj hlc
    · rw [coeff_eq_zero_of_natDegree_lt hj'] at hj
      exact absurd hj not_isUnit_zero
  obtain ⟨β, hβ⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_leadingCoeff_smul p u hu)
  rw [Algebra.smul_def] at hβ
  set q := p - C p.leadingCoeff * X ^ p.natDegree + C β * X ^ (p.natDegree - 1) with hq
  have hqu : aeval u q = 0 := aeval_step p u β (by omega) hβ hu
  have hqd : q.natDegree < d := by
    rw [← h]
    refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero (n := p.natDegree - 1) |>.mpr
      fun N hN => ?_) (by omega)
    rw [hq, coeff_step]
    have hN' : N ≠ p.natDegree - 1 := by
      have : p.natDegree - 1 < N := by exact_mod_cast hN
      omega
    by_cases hNd : N = p.natDegree
    · subst hNd
      simp [hN']
    · have : p.natDegree < N := by
        have : p.natDegree - 1 < N := by exact_mod_cast hN
        omega
      simp [hNd, hN', coeff_eq_zero_of_natDegree_lt this]
  by_cases hjq : IsUnit (q.coeff j)
  · exact ih _ hqd q ⟨j, hjq⟩ hqu rfl
  · -- the unit coefficient was cancelled: then `j = d - 1` and `β` is a unit
    have hj1 : j = p.natDegree - 1 := by
      by_contra hne
      apply hjq
      rw [hq, coeff_step]
      simpa [hjd.ne, hne] using hj
    have hβu : IsUnit β := by
      by_contra hβn
      have h1 : q.coeff j ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hjq
      have h2 : β ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hβn
      have : p.coeff j ∈ maximalIdeal A := by
        have e : q.coeff j = p.coeff j + β := by
          have : p.natDegree - 1 ≠ p.natDegree := by omega
          rw [hq, coeff_step]
          simp [hj1, this]
        have := (maximalIdeal A).sub_mem h1 h2
        rwa [e, add_sub_cancel_right] at this
      exact (mem_maximalIdeal _).mp this hj
    right
    refine ⟨p.leadingCoeff * hβu.unit⁻¹, ?_⟩
    have hβ0 : algebraMap A L β ≠ 0 :=
      (hβu.map (algebraMap A L)).ne_zero
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hβ
      exact hβ0 hβ
    rw [map_mul]
    have e : algebraMap A L (hβu.unit⁻¹ : Aˣ) = (algebraMap A L β)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, IsUnit.val_inv_mul, map_one]
    rw [e, hβ, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
    intro h0
    rw [h0, zero_mul] at hβ
    exact hβ0 hβ

/-- **A criterion for valuation rings.** A normal local domain `A` is a valuation ring if every
element of its fraction field is a root of a polynomial over `A` with a unit coefficient. -/
theorem valuationRing_of_forall_exists_isUnit_coeff [IsDomain A]
    (h : ∀ u : L, ∃ p : A[X], (∃ i, IsUnit (p.coeff i)) ∧ aeval u p = 0) :
    ValuationRing A :=
  (ValuationRing.iff_isInteger_or_isInteger A L).mpr fun u =>
    have ⟨p, hp, hu⟩ := h u
    mem_or_inv_mem_of_aeval_eq_zero p hp u hu

end Kaplansky

section Content

variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]

/-- In a valuation ring, a nonempty finite set has an element that divides all of its elements. -/
theorem exists_mem_forall_dvd (s : Finset R) (hs : s.Nonempty) : ∃ c ∈ s, ∀ x ∈ s, c ∣ x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun x hx => by
      rw [Finset.mem_singleton.mp hx]⟩
  | cons a s ha hs ih =>
    obtain ⟨c, hc, hcs⟩ := ih
    rcases ValuationRing.dvd_total a c with h | h
    · refine ⟨a, Finset.mem_cons_self _ _, fun x hx => ?_⟩
      rcases Finset.mem_cons.mp hx with rfl | hx
      exacts [dvd_rfl, h.trans (hcs x hx)]
    · refine ⟨c, Finset.mem_cons.mpr (.inr hc), fun x hx => ?_⟩
      rcases Finset.mem_cons.mp hx with rfl | hx
      exacts [h, hcs x hx]

variable {σ : Type*}

/-- **The Gauss content.** A nonzero polynomial over `R[x_1, …, x_n]` is `c q` for a nonzero
`c ∈ R` and a polynomial `q` one of whose coefficients has a coefficient equal to `1`. -/
theorem exists_eq_C_C_mul (p : (MvPolynomial σ R)[X]) (hp : p ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∃ q : (MvPolynomial σ R)[X], p = C (MvPolynomial.C c) * q ∧
      ∃ i m, (q.coeff i).coeff m = 1 := by
  classical
  let s : Finset R := p.support.biUnion fun i => (p.coeff i).support.image fun m =>
    (p.coeff i).coeff m
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hp
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hi)
    exact ⟨_, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _
      (MvPolynomial.mem_support_iff.mpr hm)⟩⟩
  obtain ⟨c, hc, hcs⟩ := exists_mem_forall_dvd s hs
  obtain ⟨i, hi, hc'⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc'
  have hdvd : ∀ i' m', (p.coeff i).coeff m ∣ (p.coeff i').coeff m' := by
    intro i' m'
    by_cases hi' : i' ∈ p.support
    · by_cases hm' : m' ∈ (p.coeff i').support
      · exact hcs _ (Finset.mem_biUnion.mpr ⟨i', hi', Finset.mem_image_of_mem _ hm'⟩)
      · rw [MvPolynomial.notMem_support_iff.mp hm']
        exact dvd_zero _
    · rw [Polynomial.notMem_support_iff.mp hi']
      simp
  obtain ⟨q, hq⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ p).mpr fun i' =>
    (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mpr (hdvd i')
  have hc0 : (p.coeff i).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  refine ⟨_, hc0, q, hq, i, m, ?_⟩
  have e : (p.coeff i).coeff m = (p.coeff i).coeff m * (q.coeff i).coeff m := by
    conv_lhs => rw [hq]
    rw [Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  exact (mul_left_cancel₀ hc0 (e.symm.trans (mul_one _).symm))

/-- A root `u` of a nonzero polynomial over `R[x_1, …, x_n]` is a root of a polynomial over `A`
with a unit coefficient, when the polynomials with a coefficient `1` become units in `A`. -/
theorem exists_isUnit_coeff_of_isAlgebraic {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    [Algebra (MvPolynomial σ R) A] [Algebra (MvPolynomial σ R) L]
    [IsScalarTower (MvPolynomial σ R) A L]
    (hinj : Function.Injective (algebraMap (MvPolynomial σ R) L))
    (hunit : ∀ g : MvPolynomial σ R, (∃ m, g.coeff m = 1) →
      IsUnit (algebraMap (MvPolynomial σ R) A g))
    (u : L) (hu : IsAlgebraic (MvPolynomial σ R) u) :
    ∃ p : A[X], (∃ i, IsUnit (p.coeff i)) ∧ aeval u p = 0 := by
  obtain ⟨p, hp0, hpu⟩ := hu
  obtain ⟨c, hc0, q, rfl, i, m, hqm⟩ := exists_eq_C_C_mul p hp0
  have hqu : aeval u q = 0 := by
    rw [map_mul, aeval_C] at hpu
    refine (mul_eq_zero.mp hpu).resolve_left ?_
    rw [← map_zero (algebraMap (MvPolynomial σ R) L)]
    exact fun h => hc0 (MvPolynomial.C_injective σ R ((hinj h).trans (map_zero _).symm))
  refine ⟨q.map (algebraMap _ A), ⟨i, ?_⟩, by rwa [aeval_map_algebraMap]⟩
  rw [coeff_map]
  exact hunit _ ⟨m, hqm⟩

/-- **A valuation-ring criterion over `R[x_1, …, x_n]`.** Let `A` be a normal local domain with
fraction field `L`, algebraic over `P = R[x_1, …, x_n]` with `P → L` injective. If every `g ∈ P`
with a coefficient `1` maps to a unit of `A`, so that `P → A` factors through the Gauss
localization `P_{𝔪_R P}`, then `A` is a valuation ring. -/
theorem valuationRing_of_isAlgebraic {A L : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsIntegrallyClosed A] [Field L] [Algebra A L] [IsFractionRing A L]
    [Algebra (MvPolynomial σ R) A] [Algebra (MvPolynomial σ R) L]
    [IsScalarTower (MvPolynomial σ R) A L]
    (hinj : Function.Injective (algebraMap (MvPolynomial σ R) L))
    (halg : Algebra.IsAlgebraic (MvPolynomial σ R) L)
    (hunit : ∀ g : MvPolynomial σ R, (∃ m, g.coeff m = 1) →
      IsUnit (algebraMap (MvPolynomial σ R) A g)) :
    ValuationRing A :=
  valuationRing_of_forall_exists_isUnit_coeff (L := L) fun u =>
    exists_isUnit_coeff_of_isAlgebraic hinj hunit u (halg.isAlgebraic u)

end Content

section Smooth

variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]

/-- The Gauss prime `𝔪_R R[x_1, …, x_n]` is prime. -/
theorem isPrime_map_C_maximalIdeal (σ : Type*) :
    (Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) (maximalIdeal R)).IsPrime := by
  rw [← ker_residue, ← MvPolynomial.ker_map]
  exact RingHom.ker_isPrime _

/-- An element of a standard étale algebra `T` over `P` is, in any field `L` over `T`, a quotient of
two elements integral over `P`; so it is algebraic over `P`. -/
theorem isAlgebraic_algebraMap_of_isStandardEtale {P T L : Type*} [CommRing P] [IsDomain P]
    [CommRing T] [Algebra P T] [Algebra.IsStandardEtale P T] [Field L] [Algebra T L] [Algebra P L]
    [IsScalarTower P T L] (y : T) : IsAlgebraic P (algebraMap T L y) := by
  obtain ⟨E⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := P) (S := T)
  obtain ⟨r, n, hr⟩ := E.exists_mul_aeval_x_g_pow_eq_aeval_x y
  have hx : IsIntegral P (algebraMap T L E.x) :=
    (IsIntegral.map (IsScalarTower.toAlgHom P T L) ⟨E.f, E.monic_f, by
      simpa [aeval_def] using E.hasMap.1⟩)
  have hint : ∀ s : P[X], IsIntegral P (algebraMap T L (aeval E.x s)) := fun s => by
    rw [← IsScalarTower.toAlgHom_apply P T L, ← aeval_algHom_apply,
      IsScalarTower.toAlgHom_apply]
    exact adjoin_le_integralClosure hx (aeval_mem_adjoin_singleton P _)
  have hg : algebraMap T L (aeval E.x E.g) ≠ 0 :=
    (E.hasMap.2.map (algebraMap T L)).ne_zero
  have e : algebraMap T L y =
      algebraMap T L (aeval E.x r) * (algebraMap T L (aeval E.x E.g) ^ n)⁻¹ := by
    rw [← hr, map_mul, map_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg), mul_one]
  rw [e]
  exact (hint r).isAlgebraic.mul ((hint E.g).isAlgebraic.pow n).inv

variable {S : Type*} [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]

/-- **The local ring of a smooth algebra at a generic point of the special fibre is a valuation
ring.** Let `R` be a valuation ring, `S` a finitely presented `R`-algebra, and `q` a prime of `S`
at which `S` is smooth, minimal among the primes containing `𝔪_R S`. Then `S_q` is a valuation
ring.

On a standard étale chart `P = R[x_1, …, x_n] → S_f`, going down for the flat `P → S_f` and the
minimality of `q` show that `q` lies over the Gauss prime `𝔪_R P`. So `S_q` is a normal local
domain (`normal_stalk_of_smoothAt`), algebraic over `P`, in which the polynomials with a coefficient
`1` are units: `valuationRing_of_isAlgebraic` applies. -/
theorem valuationRing_localization_atPrime (q : Ideal S) [q.IsPrime] [Algebra.IsSmoothAt R q]
    (hq : (maximalIdeal R).map (algebraMap R S) ≤ q)
    (hmin : ∀ q' : Ideal S, q'.IsPrime → q' ≤ q →
      (maximalIdeal R).map (algebraMap R S) ≤ q' → q' = q) :
    ∃ _ : IsDomain (Localization.AtPrime q), ValuationRing (Localization.AtPrime q) := by
  obtain ⟨hdom, hnorm⟩ := OAI.NumberTheory.Transcendence.Shared.normal_stalk_of_smoothAt R q
  refine ⟨hdom, ?_⟩
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := q)
  let P := MvPolynomial (Fin n) R
  let Sf := Localization.Away f
  let A := Localization.AtPrime q
  have hi : Submonoid.powers f ≤ q.primeCompl := Submonoid.powers_le.mpr hf
  let φ : Sf →ₐ[S] A := IsLocalization.liftAlgHom (M := .powers f) (f := Algebra.ofId S _)
    (fun y => IsLocalization.map_units _ ⟨y.val, hi y.prop⟩)
  let : Algebra Sf A := φ.toAlgebra
  have : IsScalarTower S Sf A := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : IsLocalization (q.primeCompl.map (algebraMap S Sf)) A :=
    IsLocalization.isLocalization_of_submonoid_le Sf A _ _ hi
  let : Algebra P A := ((algebraMap Sf A).comp (algebraMap P Sf)).toAlgebra
  have : IsScalarTower P Sf A := .of_algebraMap_eq' rfl
  let L := FractionRing A
  have : IsScalarTower P Sf L := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply P A L, IsScalarTower.algebraMap_apply Sf A L]; rfl
  -- `q` lies over the Gauss prime
  let 𝔪P : Ideal P := Ideal.map MvPolynomial.C (maximalIdeal R)
  have : 𝔪P.IsPrime := isPrime_map_C_maximalIdeal _
  let qf : Ideal Sf := (maximalIdeal A).comap (algebraMap Sf A)
  have hqfS : qf.comap (algebraMap S Sf) = q := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact Localization.AtPrime.under_maximalIdeal
  have hR : ∀ r : R, algebraMap S Sf (algebraMap R S r) = algebraMap P Sf (MvPolynomial.C r) :=
    fun r => by
      rw [← IsScalarTower.algebraMap_apply, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply]
  have hle : 𝔪P ≤ qf.comap (algebraMap P Sf) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hR, ← Ideal.mem_comap, hqfS]
    exact hq (Ideal.mem_map_of_mem _ hr)
  obtain ⟨Q, hQ, _, hQo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := 𝔪P)
    (q := qf.comap (algebraMap P Sf)) qf hle
  have hQP : Q.comap (algebraMap P Sf) = 𝔪P := hQo.over.symm
  have hQS : Q.comap (algebraMap S Sf) = q := by
    refine hmin _ (Ideal.comap_isPrime _ _) ((Ideal.comap_mono hQ).trans hqfS.le) ?_
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_comap, hR, ← Ideal.mem_comap, hQP]
    exact Ideal.mem_map_of_mem _ hr
  have hQq : Q = qf := by
    rw [← IsLocalization.map_under (.powers f) Sf Q, ← IsLocalization.map_under (.powers f) Sf qf]
    exact congrArg (Ideal.map (algebraMap S Sf)) (hQS.trans hqfS.symm)
  have hqfP : qf.comap (algebraMap P Sf) = 𝔪P := hQq ▸ hQP
  -- the hypotheses of `valuationRing_of_isAlgebraic`
  have hunit : ∀ g : P, (∃ m, g.coeff m = 1) → IsUnit (algebraMap P A g) := by
    rintro g ⟨m, hm⟩
    by_contra hg
    have hg' : g ∈ qf.comap (algebraMap P Sf) := (mem_maximalIdeal _).mpr hg
    rw [hqfP, MvPolynomial.mem_map_C_iff] at hg'
    have := hg' m
    rw [hm] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have : Module.Flat Sf A := IsLocalization.flat A (q.primeCompl.map (algebraMap S Sf))
  have : Module.Flat P A := Module.Flat.trans P Sf A
  have hinjA : Function.Injective (algebraMap P A) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A)
      (mem_nonZeroDivisors_of_ne_zero hg0)
    have : (1 : A) = 0 := hreg (show g • (1 : A) = g • 0 by
      rw [smul_zero, Algebra.smul_def, mul_one, hg])
    exact one_ne_zero this
  have hinj : Function.Injective (algebraMap P L) :=
    (IsFractionRing.injective A L).comp hinjA
  have halgA : ∀ a : A, IsAlgebraic P (algebraMap A L a) := by
    intro a
    obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective (q.primeCompl.map (algebraMap S Sf)) a
    have ht : algebraMap Sf L t ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply Sf A L]
      exact ((IsLocalization.map_units A t).map (algebraMap A L)).ne_zero
    have e : algebraMap A L (IsLocalization.mk' A s t) =
        algebraMap Sf L s * (algebraMap Sf L t)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ ht, IsScalarTower.algebraMap_apply Sf A L t, ← map_mul,
        IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
    rw [e]
    exact (isAlgebraic_algebraMap_of_isStandardEtale s).mul
      (isAlgebraic_algebraMap_of_isStandardEtale (t : Sf)).inv
  have halg : Algebra.IsAlgebraic P L := ⟨fun u => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) u
    rw [div_eq_mul_inv]
    exact (halgA a).mul (halgA b).inv⟩
  exact valuationRing_of_isAlgebraic (σ := Fin n) (L := L) hinj halg hunit

end Smooth

end SectionConjecture.GaussValuation
