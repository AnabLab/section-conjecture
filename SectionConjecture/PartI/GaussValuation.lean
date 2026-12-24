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
import TauCeti.FieldTheory.FunctionField.Basic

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

open Polynomial IsLocalRing TauCeti IntermediateField

universe u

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

/-- **The local ring of a smooth algebra at a generic point of the special fibre.** Let `R` be a
valuation ring with fraction field `K`, `S` a finitely presented `R`-algebra, and `q` a prime of
`S` at which `S` is smooth, minimal among the primes containing `𝔪_R S`. Let `B = S_q`, a domain
with fraction field `L` of transcendence degree `1` over `K`. Then `B` is a valuation ring, and its
residue field is a function field over the residue field of `R`.

On a standard étale chart `P = R[x_1, …, x_n] → S_f`, going down for the flat `P → S_f` and the
minimality of `q` show that `q` lies over the Gauss prime `𝔪_R P`. So `B` is a normal local domain
(`normal_stalk_of_smoothAt`), algebraic over `P`, in which the polynomials with a coefficient `1`
are units, and `valuationRing_of_isAlgebraic` applies. The `x_i` form a transcendence basis of
`L / K`, so `n = 1`. The residue field of `B` is finite over that of `P_{𝔪_R P}`, which is generated
by the residue `y` of `x_1`, and `y` is transcendental over the residue field of `R`. -/
theorem valuationRing_and_isFunctionField {R S B K L : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (q : Ideal S) [q.IsPrime] [Algebra.IsSmoothAt R q]
    (hq : (maximalIdeal R).map (algebraMap R S) ≤ q)
    (hmin : ∀ q' : Ideal S, q'.IsPrime → q' ≤ q →
      (maximalIdeal R).map (algebraMap R S) ≤ q' → q' = q)
    [CommRing B] [IsDomain B] [Algebra S B] [IsLocalization.AtPrime B q] [Algebra R B]
    [IsScalarTower R S B] [IsLocalRing B] [IsLocalHom (algebraMap R B)]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]
    (htr : Algebra.trdeg K L = 1) :
    ValuationRing B ∧ IsFunctionField (ResidueField R) (ResidueField B) := by
  have hnorm : IsIntegrallyClosed B := by
    obtain ⟨-, h⟩ := OAI.NumberTheory.Transcendence.Shared.normal_stalk_of_smoothAt R q
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) B).toRingEquiv
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := q)
  let P := MvPolynomial (Fin n) R
  let Sf := Localization.Away f
  have hi : Submonoid.powers f ≤ q.primeCompl := Submonoid.powers_le.mpr hf
  let φ : Sf →ₐ[S] B := IsLocalization.liftAlgHom (M := .powers f) (f := Algebra.ofId S _)
    (fun y => IsLocalization.map_units _ ⟨y.val, hi y.prop⟩)
  let : Algebra Sf B := φ.toAlgebra
  have : IsScalarTower S Sf B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : IsLocalization (q.primeCompl.map (algebraMap S Sf)) B :=
    IsLocalization.isLocalization_of_submonoid_le Sf B _ _ hi
  let : Algebra P B := ((algebraMap Sf B).comp (algebraMap P Sf)).toAlgebra
  have : IsScalarTower P Sf B := .of_algebraMap_eq' rfl
  let : Algebra P L := ((algebraMap B L).comp (algebraMap P B)).toAlgebra
  have : IsScalarTower P B L := .of_algebraMap_eq' rfl
  let : Algebra Sf L := ((algebraMap B L).comp (algebraMap Sf B)).toAlgebra
  have : IsScalarTower Sf B L := .of_algebraMap_eq' rfl
  have : IsScalarTower P Sf L := .of_algebraMap_eq' rfl
  have hRP : ∀ r : R, algebraMap P B (MvPolynomial.C r) = algebraMap R B r := fun r => by
    change algebraMap Sf B (algebraMap P Sf (MvPolynomial.C r)) = _
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R P Sf,
      IsScalarTower.algebraMap_apply R S Sf, ← IsScalarTower.algebraMap_apply S Sf B,
      ← IsScalarTower.algebraMap_apply R S B]
  -- `q` lies over the Gauss prime
  let 𝔪P : Ideal P := Ideal.map MvPolynomial.C (maximalIdeal R)
  have : 𝔪P.IsPrime := isPrime_map_C_maximalIdeal _
  let qf : Ideal Sf := (maximalIdeal B).comap (algebraMap Sf B)
  have hqfS : qf.comap (algebraMap S Sf) = q := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact IsLocalization.AtPrime.under_maximalIdeal B q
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
  have hmemP : ∀ g : P, algebraMap P B g ∈ maximalIdeal B ↔ g ∈ 𝔪P := fun g => by
    rw [← hqfP]
    rfl
  -- the hypotheses of `valuationRing_of_isAlgebraic`
  have hunit : ∀ g : P, (∃ m, g.coeff m = 1) → IsUnit (algebraMap P B g) := by
    rintro g ⟨m, hm⟩
    by_contra hg
    have hg' := (hmemP g).mp ((mem_maximalIdeal _).mpr hg)
    rw [MvPolynomial.mem_map_C_iff] at hg'
    have := hg' m
    rw [hm] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have : Module.Flat Sf B := IsLocalization.flat B (q.primeCompl.map (algebraMap S Sf))
  have : Module.Flat P B := Module.Flat.trans P Sf B
  have hinjB : Function.Injective (algebraMap P B) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B)
      (mem_nonZeroDivisors_of_ne_zero hg0)
    have : (1 : B) = 0 := hreg (show g • (1 : B) = g • 0 by
      rw [smul_zero, Algebra.smul_def, mul_one, hg])
    exact one_ne_zero this
  have hinj : Function.Injective (algebraMap P L) :=
    (IsFractionRing.injective B L).comp hinjB
  have halgB : ∀ b : B, IsAlgebraic P (algebraMap B L b) := by
    intro b
    obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective (q.primeCompl.map (algebraMap S Sf)) b
    have ht : algebraMap Sf L t ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply Sf B L]
      exact ((IsLocalization.map_units B t).map (algebraMap B L)).ne_zero
    have e : algebraMap B L (IsLocalization.mk' B s t) =
        algebraMap Sf L s * (algebraMap Sf L t)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ ht, IsScalarTower.algebraMap_apply Sf B L t, ← map_mul,
        IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
    rw [e]
    exact (isAlgebraic_algebraMap_of_isStandardEtale s).mul
      (isAlgebraic_algebraMap_of_isStandardEtale (t : Sf)).inv
  have halg : Algebra.IsAlgebraic P L := ⟨fun u => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) u
    rw [div_eq_mul_inv]
    exact (halgB a).mul (halgB b).inv⟩
  refine ⟨valuationRing_of_isAlgebraic (σ := Fin n) (L := L) hinj halg hunit, ?_⟩
  -- `n = 1`: the `x_i` form a transcendence basis of `L / K`
  have hRL : ∀ r : R, algebraMap P L (MvPolynomial.C r) = algebraMap R L r := fun r => by
    rw [IsScalarTower.algebraMap_apply P B L, hRP, ← IsScalarTower.algebraMap_apply]
  let x : Fin n → L := fun i => algebraMap P L (MvPolynomial.X i)
  have haeval : ∀ g : P, MvPolynomial.aeval x g = algebraMap P L g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C, hRL]
    | add g h hg hh => rw [map_add, map_add, hg, hh]
    | mul_X g i hg => rw [map_mul, map_mul, hg, MvPolynomial.aeval_X]
  have hind : AlgebraicIndependent R x := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro a b hab
    exact hinj (by rwa [haeval, haeval] at hab)
  have hbasis : IsTranscendenceBasis R x := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun u => ?_⟩
    let fP : P →+* Algebra.adjoin R (Set.range x) :=
      (algebraMap P L).codRestrict (Algebra.adjoin R (Set.range x)) fun g => by
        rw [← haeval, Algebra.adjoin_range_eq_range_aeval]
        exact ⟨g, rfl⟩
    have hfP : Function.Injective fP := fun a b hab => hinj (congrArg Subtype.val hab)
    exact (halg.isAlgebraic u).ringHom_of_comp_eq fP (RingHom.id L) hfP (RingHom.ext fun _ => rfl)
  have hn : n = 1 := by
    have h1 := hbasis.lift_cardinalMk_eq_trdeg
    have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
    have h2 := trdeg_add_eq R K (A := L)
    rw [trdeg_eq_zero, zero_add, htr] at h2
    rw [← h2, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_one] at h1
    exact_mod_cast h1
  subst hn
  -- the residue field: finite over that of the Gauss localization `V = P_{𝔪_R P}`
  let V := Localization.AtPrime 𝔪P
  have hVu : ∀ g : 𝔪P.primeCompl, IsUnit (algebraMap P B g) := fun g => by
    by_contra h
    exact g.2 ((hmemP g).mp ((mem_maximalIdeal _).mpr h))
  let ψ : V →ₐ[P] B :=
    IsLocalization.liftAlgHom (M := 𝔪P.primeCompl) (f := Algebra.ofId P B) hVu
  let : Algebra V B := ψ.toAlgebra
  have : IsScalarTower P V B := .of_algebraMap_eq' ψ.comp_algebraMap.symm
  have : IsLocalHom (algebraMap V B) := ⟨fun a ha => by
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪P.primeCompl a
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    intro hg
    have h1 : algebraMap V B (IsLocalization.mk' V g s) * algebraMap P B s =
        algebraMap P B g := by
      rw [IsScalarTower.algebraMap_apply P V B s, ← map_mul, IsLocalization.mk'_spec,
        ← IsScalarTower.algebraMap_apply]
    have h2 : IsUnit (algebraMap P B g) := h1 ▸ ha.mul (hVu s)
    exact (mem_maximalIdeal _).mp ((hmemP g).mpr hg) h2⟩
  have : Algebra.FormallyUnramified Sf B :=
    .of_isLocalization (q.primeCompl.map (algebraMap S Sf))
  have : Algebra.FormallyUnramified P B := .comp P Sf B
  have : Algebra.FormallyUnramified V B := .of_restrictScalars P V B
  have : Algebra.EssFiniteType Sf B :=
    .of_isLocalization B (q.primeCompl.map (algebraMap S Sf))
  have : Algebra.EssFiniteType P B := .comp P Sf B
  have : Algebra.EssFiniteType V B := .of_comp P V B
  -- the residue `y` of `x_1` generates the residue field of `V`
  let κ := ResidueField R
  let E := ResidueField B
  let y : E := residue B (algebraMap P B (MvPolynomial.X 0))
  have hres : ∀ r : R, residue B (algebraMap P B (MvPolynomial.C r)) =
      algebraMap κ E (residue R r) := fun r => by
    rw [hRP, ResidueField.algebraMap_residue]
  have hgen : ∀ g : P, residue B (algebraMap P B g) ∈ κ⟮y⟯ := fun g => by
    induction g using MvPolynomial.induction_on with
    | C r => rw [hres]; exact IntermediateField.algebraMap_mem _ _
    | add g h hg hh => rw [map_add, map_add]; exact add_mem hg hh
    | mul_X g i hg =>
      rw [map_mul, map_mul, Subsingleton.elim i 0]
      exact mul_mem hg (IntermediateField.mem_adjoin_simple_self κ y)
  have himage : ∀ v : ResidueField V, algebraMap (ResidueField V) E v ∈ κ⟮y⟯ := fun v => by
    obtain ⟨w, rfl⟩ := residue_surjective v
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪P.primeCompl w
    rw [ResidueField.algebraMap_residue]
    have h1 : residue B (algebraMap V B (IsLocalization.mk' V g s)) *
        residue B (algebraMap P B s) = residue B (algebraMap P B g) := by
      rw [← map_mul, IsScalarTower.algebraMap_apply P V B s, ← map_mul, IsLocalization.mk'_spec,
        ← IsScalarTower.algebraMap_apply]
    have hs : residue B (algebraMap P B s) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff]
      exact fun h => (mem_maximalIdeal _).mp h (hVu s)
    rw [← eq_mul_inv_iff_mul_eq₀ hs] at h1
    rw [h1]
    exact mul_mem (hgen g) (inv_mem (hgen s))
  let ι : ResidueField V →+* κ⟮y⟯ := (algebraMap (ResidueField V) E).codRestrict κ⟮y⟯ himage
  let : Algebra (ResidueField V) κ⟮y⟯ := ι.toAlgebra
  have : IsScalarTower (ResidueField V) κ⟮y⟯ E := .of_algebraMap_eq fun _ => rfl
  have hfin : FiniteDimensional κ⟮y⟯ E :=
    Module.Finite.of_restrictScalars_finite (ResidueField V) κ⟮y⟯ E
  -- `y` is transcendental over `κ`
  have htrans : Transcendental κ y := by
    rintro ⟨h, hh0, hy⟩
    obtain ⟨H, rfl⟩ := Polynomial.map_surjective (residue R) residue_surjective h
    let G : P := Polynomial.aeval (MvPolynomial.X 0) H
    have hG : residue B (algebraMap P B G) = 0 := by
      rw [← hy]
      simp only [G, Polynomial.aeval_def, ← RingHom.comp_apply, Polynomial.hom_eval₂,
        Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext fun r => by simpa [MvPolynomial.algebraMap_eq] using hres r
    have hGm : G ∈ 𝔪P := (hmemP G).mp ((residue_eq_zero_iff _).mp hG)
    have hmap : MvPolynomial.map (residue R) G = 0 := by
      rw [← RingHom.mem_ker, MvPolynomial.ker_map, ker_residue]
      exact hGm
    have e2 : MvPolynomial.map (residue R) G =
        Polynomial.aeval (MvPolynomial.X 0) (H.map (residue R)) := by
      simp only [G, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map,
        MvPolynomial.map_X]
      congr 1
      exact RingHom.ext fun r => by simp [MvPolynomial.algebraMap_eq]
    rw [e2] at hmap
    exact hh0 ((transcendental_iff_injective.mp (MvPolynomial.transcendental_X (R := κ) 0))
      (hmap.trans (map_zero _).symm))
  exact ⟨y, htrans, hfin⟩

end Smooth

end SectionConjecture.GaussValuation
