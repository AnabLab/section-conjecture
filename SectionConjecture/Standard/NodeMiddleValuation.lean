import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Valuation rings that dominate a normal local domain

Let `A` be an integrally closed local domain with field of fractions `M`, and `t = x / y` for `x`,
`y` in the maximal ideal of `A`, under the hypotheses below.

* `exists_dominates`: some valuation ring of `M` dominates `A` and gives `t` a transcendental
  residue.
* `eq_of_residueTranscendental`: such a valuation ring is unique.

These are used for the valuation of the middle component of a node in
`SectionConjecture.Standard.NodeInvariantValuation`.
-/

noncomputable section

namespace SectionConjecture.NodeMiddle

open IsLocalRing Polynomial

variable {A M : Type*} [CommRing A] [IsLocalRing A] [Field M] [Algebra A M]

variable (A) in
/-- The valuation ring `R` of `M` dominates the local ring `A`. -/
def Dominates (R : ValuationSubring M) : Prop :=
  (∀ a : A, R.valuation (algebraMap A M a) ≤ 1) ∧
    ∀ a ∈ maximalIdeal A, R.valuation (algebraMap A M a) < 1

/-- Units of `A` are units of a dominating valuation ring. -/
theorem Dominates.eq_one {R : ValuationSubring M} (h : Dominates A R) {a : A}
    (ha : a ∉ maximalIdeal A) : R.valuation (algebraMap A M a) = 1 := by
  obtain ⟨b, hb⟩ := (notMem_maximalIdeal.mp ha).exists_right_inv
  refine (h.1 a).antisymm ?_
  have h1 : R.valuation (algebraMap A M a) * R.valuation (algebraMap A M b) = 1 := by
    rw [← map_mul, ← map_mul, hb, map_one, map_one]
  rw [← h1]
  exact mul_le_of_le_one_right' (h.1 b)

variable (A) in
/-- The residue of `t` in the valuation ring `R`, which dominates `A`, is transcendental over the
residue field of `A`: the value at `t` of a polynomial over `A` with a unit among its coefficients
is a unit of `R`. -/
def ResidueTranscendental (R : ValuationSubring M) (t : M) : Prop :=
  ∀ p : A[X], (∃ i, p.coeff i ∉ maximalIdeal A) → R.valuation (aeval t p) = 1

/-- An element with transcendental residue is a unit. -/
theorem ResidueTranscendental.eq_one {R : ValuationSubring M} {t : M}
    (h : ResidueTranscendental A R t) : R.valuation t = 1 := by
  have := h X ⟨1, by simp⟩
  rwa [aeval_X] at this

/-- Residual transcendence does not change if `t` is multiplied by a unit of `A`. -/
theorem ResidueTranscendental.unit_mul {R : ValuationSubring M} {t : M}
    (h : ResidueTranscendental A R t) {u : A} (hu : IsUnit u) :
    ResidueTranscendental A R (algebraMap A M u * t) := by
  rintro p ⟨i, hi⟩
  have h1 := h (p.comp (C u * X)) ⟨i, by
    rw [comp_C_mul_X_coeff, notMem_maximalIdeal]
    exact (notMem_maximalIdeal.mp hi).mul (hu.pow i)⟩
  rwa [aeval_comp, map_mul, aeval_C, aeval_X] at h1

/-- Residual transcendence of the inverse. -/
theorem ResidueTranscendental.inv {R : ValuationSubring M} {t : M}
    (h : ResidueTranscendental A R t) : ResidueTranscendental A R t⁻¹ := by
  rintro p ⟨i, hi⟩
  have ht : t ≠ 0 := by
    rintro rfl
    simpa using h.eq_one
  have h1 := h p.reverse ⟨revAt p.natDegree i, by
    rwa [reverse, coeff_reflect, revAt_invol]⟩
  let := invertibleOfNonzero (inv_ne_zero ht)
  have h2 := eval₂_reverse_mul_pow (algebraMap A M) t⁻¹ p
  rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def] at h2
  rw [← h2, map_mul, h1, map_pow, map_inv₀, h.eq_one]
  simp

variable [IsFractionRing A M]

/-- If neither `t` nor `1 / t` lies in the integrally closed local ring `A`, then the coefficients
of every polynomial relation of `t` over `A` are nonunits (A. Seidenberg). -/
theorem coeff_mem_of_aeval_eq_zero [IsIntegrallyClosed A] {t : M}
    (ht : t ∉ (algebraMap A M).range) (ht' : t⁻¹ ∉ (algebraMap A M).range) {p : A[X]}
    (hp : aeval t p = 0) (i : ℕ) : p.coeff i ∈ maximalIdeal A := by
  -- the coefficients of `p` of degree above `n` are `0`
  have key (n : ℕ) : ∀ p : A[X], p.natDegree ≤ n → aeval t p = 0 →
      ∀ i, p.coeff i ∈ maximalIdeal A := by
    induction n with
    | zero =>
      intro p hn hp i
      rw [eq_C_of_natDegree_le_zero hn, aeval_C, map_eq_zero_iff _
        (IsFractionRing.injective A M)] at hp
      rw [eq_C_of_natDegree_le_zero hn, hp]
      simp
    | succ n ih =>
      intro p hn hp
      -- `a t` is integral, for the leading coefficient `a`
      have hint : IsIntegral A (algebraMap A M (p.coeff (n + 1)) * t) := by
        rcases eq_or_ne (p.coeff (n + 1)) 0 with h0 | h0
        · rw [h0, map_zero, zero_mul]
          exact isIntegral_zero
        have hd : p.natDegree = n + 1 := hn.antisymm (le_natDegree_of_ne_zero h0)
        have := isIntegral_leadingCoeff_smul p t hp
        rwa [leadingCoeff, hd, Algebra.smul_def] at this
      obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      have ha : p.coeff (n + 1) ∈ maximalIdeal A := by
        intro hu
        obtain ⟨c, hc⟩ := hu.exists_left_inv
        refine ht ⟨c * b, ?_⟩
        rw [map_mul, hb, ← mul_assoc, ← map_mul, hc, map_one, one_mul]
      have hbm : b ∈ maximalIdeal A := by
        intro hu
        obtain ⟨c, hc⟩ := hu.exists_left_inv
        have h1 : algebraMap A M (c * p.coeff (n + 1)) * t = 1 := by
          rw [map_mul, mul_assoc, ← hb, ← map_mul, hc, map_one]
        exact ht' ⟨_, eq_inv_of_mul_eq_one_left h1⟩
      let q : A[X] := p.erase (n + 1) + C b * X ^ n
      have hpq : p = C (p.coeff (n + 1)) * X ^ (n + 1) + p.erase (n + 1) := by
        rw [C_mul_X_pow_eq_monomial, monomial_add_erase]
      have hq : aeval t q = 0 := by
        rw [hpq, map_add, map_mul, aeval_C, map_pow, aeval_X, pow_succ, mul_left_comm, ← mul_assoc,
          mul_assoc] at hp
        simp only [q, map_add, map_mul, aeval_C, map_pow, aeval_X]
        rw [hb, ← hp]
        ring
      have hqn : q.natDegree ≤ n := by
        refine natDegree_add_le_of_degree_le ?_ (natDegree_C_mul_X_pow_le _ _)
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rcases eq_or_ne N (n + 1) with rfl | h
        · exact erase_same ..
        · rw [erase_ne _ h]
          exact coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by omega))
      intro i
      rcases eq_or_ne i (n + 1) with rfl | hi
      · exact ha
      have h1 := ih q hqn hq i
      rw [coeff_add, erase_ne _ hi, coeff_C_mul] at h1
      exact (Submodule.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hbm)).mp h1
  exact key _ p le_rfl hp i

/-- **Existence.** If neither `t` nor `1 / t` lies in the integrally closed local ring `A`, then
some valuation ring dominates `A` and has `t` as a unit with residue transcendental over the residue
field of `A`. -/
theorem exists_dominates [IsIntegrallyClosed A] {t : M}
    (ht : t ∉ (algebraMap A M).range) (ht' : t⁻¹ ∉ (algebraMap A M).range) :
    ∃ R : ValuationSubring M, Dominates A R ∧ ResidueTranscendental A R t := by
  let f : A[X] →+* M := (aeval t : A[X] →ₐ[A] M).toRingHom
  let 𝔪 := (maximalIdeal A).map (C : A →+* A[X])
  have h𝔪 : 𝔪.IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hker : RingHom.ker f.rangeRestrict ≤ 𝔪 := by
    intro p hp
    have hp' : aeval t p = 0 := congrArg Subtype.val hp
    exact Ideal.mem_map_C_iff.mpr (coeff_mem_of_aeval_eq_zero ht ht' hp')
  let 𝔫 := 𝔪.map f.rangeRestrict
  have h𝔫 : 𝔫.IsPrime := Ideal.map_isPrime_of_surjective f.rangeRestrict_surjective hker
  have hcomap : 𝔫.comap f.rangeRestrict = 𝔪 := by
    rw [Ideal.comap_map_of_surjective _ f.rangeRestrict_surjective]
    exact sup_eq_left.mpr hker
  obtain ⟨R, hR, hloc⟩ := (LocalSubring.ofPrime f.range 𝔫).exists_le_valuationSubring
  have hle (p : A[X]) : f p ∈ R := hR (LocalSubring.le_ofPrime _ _ ⟨p, rfl⟩)
  have hunit (p : A[X]) : p ∉ 𝔪 ↔ R.valuation (f p) = 1 := by
    have h1 : p ∉ 𝔪 ↔ IsUnit (algebraMap f.range (LocalSubring.ofPrime f.range 𝔫).toSubring
        (f.rangeRestrict p)) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔫, ← hcomap]
      rfl
    rw [h1, ← isUnit_map_iff (Subring.inclusion hR)]
    exact (R.valuation_eq_one_iff ⟨f p, hle p⟩)
  have hC (a : A) : f (C a) = algebraMap A M a := aeval_C t a
  refine ⟨R, ⟨fun a => ?_, fun a ha => ?_⟩, ?_⟩
  · rw [← hC, R.valuation_le_one_iff]
    exact hle _
  · refine lt_of_le_of_ne ?_ ?_
    · rw [← hC, R.valuation_le_one_iff]
      exact hle _
    · rw [← hC]
      exact fun h => (hunit _).mpr h (Ideal.mem_map_of_mem _ ha)
  · rintro p ⟨i, hi⟩
    exact (hunit p).mp fun h => hi (Ideal.mem_map_C_iff.mp h i)

/-- A nonzero element is in the maximal ideal of a valuation ring if and only if its inverse is not
in the ring. -/
theorem valuation_lt_one_iff_inv_notMem {R : ValuationSubring M} {z : M} (hz : z ≠ 0) :
    R.valuation z < 1 ↔ z⁻¹ ∉ R := by
  rw [← R.valuation_le_one_iff, map_inv₀, not_le,
    one_lt_inv₀ ((Valuation.pos_iff R.valuation).mpr hz)]

/-- Whether the quotient of `ϖ ^ n * f` and `ϖ ^ k * g` lies in a valuation ring with `ϖ` in its
maximal ideal and units `f` and `g` depends on the exponents only. -/
theorem div_mem_of_pow {R R' : ValuationSubring M} {ϖ : M}
    (hϖ : R.valuation ϖ < 1) (hϖ0 : ϖ ≠ 0) (hϖ' : R'.valuation ϖ < 1) {n k : ℕ} {f g : M}
    (hf : R.valuation f = 1) (hf' : R'.valuation f = 1) (hg : R.valuation g = 1)
    (hg' : R'.valuation g = 1) (hz : ϖ ^ n * f / (ϖ ^ k * g) ∈ R) :
    ϖ ^ n * f / (ϖ ^ k * g) ∈ R' := by
  have hle : k ≤ n := by
    by_contra hlt
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hlt)
    have h1 := (R.valuation_le_one_iff _).mpr hz
    rw [map_div₀, map_mul, map_mul, hf, hg, mul_one, mul_one,
      show n + j + 1 = (j + 1) + n by ring, pow_add ϖ (j + 1) n, map_mul,
      div_mul_cancel_right₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero n hϖ0))] at h1
    have h2 : R.valuation (ϖ ^ (j + 1)) < 1 := by
      rw [map_pow]
      exact pow_lt_one₀ zero_le hϖ (by omega)
    have h3 : 0 < R.valuation (ϖ ^ (j + 1)) :=
      (Valuation.pos_iff _).mpr (pow_ne_zero _ hϖ0)
    exact absurd h1 (not_le.mpr ((one_lt_inv₀ h3).mpr h2))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [← R'.valuation_le_one_iff, map_div₀, map_mul, map_mul, hf', hg', mul_one, mul_one,
    pow_add, map_mul, mul_div_cancel_left₀ _ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero k hϖ0)),
    map_pow]
  exact pow_le_one₀ zero_le hϖ'.le

/-- **Uniqueness.** Let `A` be a noetherian local domain, and `ϖ`, `t` elements of its field of
fractions such that `ϖ` divides the maximal ideal of `A` in `A[ϖ, t, 1 / t]`. Then at most one
valuation ring dominates `A`, has `ϖ` in its maximal ideal, and has `t` as a unit with residue
transcendental over the residue field of `A`. -/
theorem eq_of_residueTranscendental [IsNoetherianRing A] {R R' : ValuationSubring M}
    (hR : Dominates A R) (hR' : Dominates A R') {ϖ t : M} (hϖ0 : ϖ ≠ 0)
    (hϖ : R.valuation ϖ < 1) (hϖ' : R'.valuation ϖ < 1)
    (ht : ResidueTranscendental A R t) (ht' : ResidueTranscendental A R' t)
    (hm : ∀ a ∈ maximalIdeal A, ∃ b ∈ Algebra.adjoin A {ϖ, t, t⁻¹}, algebraMap A M a = ϖ * b) :
    R = R' := by
  let B := Algebra.adjoin A {ϖ, t, t⁻¹}
  have hϖB : ϖ ∈ B := Algebra.subset_adjoin (by simp)
  have htB : t ∈ B := Algebra.subset_adjoin (by simp)
  have htB' : t⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simpa using ht.eq_one
  have hBR {S : ValuationSubring M} (hS : Dominates A S) (h1 : S.valuation ϖ < 1)
      (h2 : ResidueTranscendental A S t) {b : M} (hb : b ∈ B) : S.valuation b ≤ 1 := by
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact h1.le
      · exact h2.eq_one.le
      · exact h2.inv.eq_one.le
    | algebraMap a => exact hS.1 a
    | add x y _ _ hx hy => exact (S.valuation.map_add x y).trans (max_le hx hy)
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  -- modulo `ϖ`, elements of `B` are Laurent polynomials in `t`
  have h1 {g : M} (hg : g ∈ B) : ∃ (p : A[X]) (N : ℕ), ∃ b ∈ B,
      g * t ^ N = aeval t p + ϖ * b := by
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, 0, 1, B.one_mem, by simp⟩
      · exact ⟨X, 0, 0, B.zero_mem, by simp⟩
      · exact ⟨1, 1, 0, B.zero_mem, by simp [ht0]⟩
    | algebraMap a => exact ⟨C a, 0, 0, B.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, N, b, hb, h⟩ := hx
      obtain ⟨p', N', b', hb', h'⟩ := hy
      refine ⟨p * X ^ N' + p' * X ^ N, N + N', b * t ^ N' + b' * t ^ N,
        B.add_mem (B.mul_mem hb (B.pow_mem htB _)) (B.mul_mem hb' (B.pow_mem htB _)), ?_⟩
      simp only [map_add, map_mul, map_pow, aeval_X]
      linear_combination t ^ N' * h + t ^ N * h'
    | mul x y _ hy' hx hy =>
      obtain ⟨p, N, b, hb, h⟩ := hx
      obtain ⟨p', N', b', hb', h'⟩ := hy
      refine ⟨p * p', N + N', b * (y * t ^ N') + aeval t p * b', B.add_mem
        (B.mul_mem hb (B.mul_mem hy' (B.pow_mem htB _))) (B.mul_mem ?_ hb'), ?_⟩
      · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton A t)
      simp only [map_mul]
      linear_combination (y * t ^ N') * h + aeval t p * h'
  have h2 {g : M} (hg : g ∈ B) : (∃ b ∈ B, g = ϖ * b) ∨
      (R.valuation g = 1 ∧ R'.valuation g = 1) := by
    obtain ⟨p, N, b, hb, h⟩ := h1 hg
    by_cases hp : ∃ i, p.coeff i ∉ maximalIdeal A
    · right
      have key {S : ValuationSubring M} (hS : Dominates A S) (h1 : S.valuation ϖ < 1)
          (h2 : ResidueTranscendental A S t) : S.valuation g = 1 := by
        have h3 : S.valuation (ϖ * b) < 1 := by
          rw [map_mul]
          exact mul_lt_one_of_lt_of_le h1 (hBR hS h1 h2 hb)
        have h4 := congrArg S.valuation h
        rw [Valuation.map_add_eq_of_lt_left _ (by rw [h2 p hp]; exact h3), h2 p hp, map_mul,
          map_pow, h2.eq_one, one_pow, mul_one] at h4
        exact h4
      exact ⟨key hR hϖ ht, key hR' hϖ' ht'⟩
    · left
      push Not at hp
      have h3 : ∃ c ∈ B, aeval t p = ϖ * c := by
        choose c hc hc' using fun i => hm _ (hp i)
        refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), c i * t ^ i,
          B.sum_mem fun i _ => B.mul_mem (hc i) (B.pow_mem htB i), ?_⟩
        rw [aeval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, hc', mul_assoc]
      obtain ⟨c, hc, hpc⟩ := h3
      refine ⟨(c + b) * t⁻¹ ^ N, B.mul_mem (B.add_mem hc hb) (B.pow_mem htB' N), ?_⟩
      have h4 : t⁻¹ ^ N * t ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
      linear_combination (-g) * h4 + t⁻¹ ^ N * h + t⁻¹ ^ N * hpc
  -- hence they are powers of `ϖ` up to units
  have hBft : Algebra.FiniteType A B :=
    B.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨_, Set.toFinite _, rfl⟩)
  have hBn : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have h3 {g : M} (hg : g ∈ B) (hg0 : g ≠ 0) : ∃ (n : ℕ) (g' : M), g = ϖ ^ n * g' ∧
      R.valuation g' = 1 ∧ R'.valuation g' = 1 := by
    have hnu : ¬ IsUnit (⟨ϖ, hϖB⟩ : B) := by
      intro hu
      obtain ⟨c, hc⟩ := hu.exists_right_inv
      have h4 : ϖ * (c : M) = 1 := congrArg Subtype.val hc
      have h5 := congrArg R.valuation h4
      rw [map_mul, map_one] at h5
      exact (mul_lt_one_of_lt_of_le hϖ (hBR hR hϖ ht c.2)).ne h5
    have hfin := FiniteMultiplicity.of_not_isUnit hnu
      (b := (⟨g, hg⟩ : B)) (fun h => hg0 (congrArg Subtype.val h))
    obtain ⟨g', hg', hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    refine ⟨_, g', congrArg Subtype.val hg', (h2 g'.2).resolve_left ?_⟩
    rintro ⟨b, hb, h⟩
    exact hnd ⟨⟨b, hb⟩, Subtype.ext h⟩
  have h4 (a : A) (ha : a ≠ 0) := h3 (B.algebraMap_mem a)
    ((map_ne_zero_iff _ (IsFractionRing.injective A M)).mpr ha)
  have h5 {S S' : ValuationSubring M} (hS : S.valuation ϖ < 1) (hS' : S'.valuation ϖ < 1)
      (h : ∀ a : A, a ≠ 0 → ∃ (n : ℕ) (g : M), algebraMap A M a = ϖ ^ n * g ∧ S.valuation g = 1 ∧
        S'.valuation g = 1) : S ≤ S' := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact S'.zero_mem
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hz0
    obtain ⟨n, f, hf, hf1, hf1'⟩ := h a ha0
    obtain ⟨k, g, hg, hg1, hg1'⟩ := h b (nonZeroDivisors.ne_zero hb)
    rw [hf, hg] at hz ⊢
    exact div_mem_of_pow hS hϖ0 hS' hf1 hf1' hg1 hg1' hz
  refine le_antisymm (h5 hϖ hϖ' h4) (h5 hϖ' hϖ fun a ha => ?_)
  obtain ⟨n, g, h, h5, h6⟩ := h4 a ha
  exact ⟨n, g, h, h6, h5⟩

end SectionConjecture.NodeMiddle
