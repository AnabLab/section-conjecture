import Mathlib.RingTheory.MvPowerSeries.Expand
import SectionConjecture.Foundations.MvFormalGroupInverse
import SectionConjecture.Foundations.MvFormalGroupSum

/-!
# The formal group difference and the Frobenius congruence

Two steps of the proof of `eq:multival` in Lemma 2.2 (`intnorms.tex`, lines 134–147).

* `MvFormalGroup.exists_formalDifference` (lines 134–140): two tuples `a ≡ b` modulo an ideal
  `𝔞` have a formal difference `Δ = F(a, ι(b))` with coefficients in `𝔞` and
  `ℓ(Δ) = ℓ(a) - ℓ(b)` for every logarithm `ℓ` of `F`.
* `MvFormalGroup.FrobeniusCongruence.exists_natCast_mul_coeff_eq` (lines 141–147): under the
  Frobenius congruence, for `r ≥ 1` there is a tuple `Δ` with coefficients in `𝔪` such that
  `p^(r(D-1)) c_I` is the coefficient of `X^I` in `ℓ(Δ)` whenever some `I_i` is not divisible
  by `p^(rD)`. Here `Δ = H -_F H'` for `H = [p^(r(D-1))]_F(X)` and the part `H'` of `H` in the
  `X_i^(p^(rD))`.
-/

noncomputable section

namespace SectionConjecture.MvFormalGroup

open MvPowerSeries

variable {R : Type*} [CommRing R] {g : ℕ} (F : MvFormalGroup R g)

/-- **The formal group difference** (`intnorms.tex`, lines 134–140). Let `a` and `b` be tuples of
power series over `R` without constant term that are congruent modulo an ideal `𝔞`. Their
formal difference `Δ = F(a, ι(b))`, where `ι` is the formal inverse of `F`, has no constant term,
has its coefficients in `𝔞`, and satisfies `ℓ(Δ) = ℓ(a) - ℓ(b)` for every logarithm `ℓ` of `F`.
-/
theorem exists_formalDifference (𝔞 : Ideal R) {τ : Type*} {a b : Fin g → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i J, coeff J (a i) - coeff J (b i) ∈ 𝔞) :
    ∃ Δ : Fin g → MvPowerSeries τ R, (∀ i, constantCoeff (Δ i) = 0) ∧
      (∀ i J, coeff J (Δ i) ∈ 𝔞) ∧
      ∀ (K : Type*) [CommRing K] (φ : R →+* K) (ℓ : Fin g → MvPowerSeries (Fin g) K),
        F.IsLogarithm φ ℓ → ∀ k, subst (fun i => (Δ i).map φ) (ℓ k) =
          subst (fun i => (a i).map φ) (ℓ k) - subst (fun i => (b i).map φ) (ℓ k) := by
  obtain ⟨ι, hι₀, hι⟩ := F.exists_inverse
  have hbs : HasSubst b := hasSubst_of_constantCoeff_zero hb
  -- `ι(b)`, and `F(b, ι(b)) = 0`
  set ιb : Fin g → MvPowerSeries τ R := fun i => subst b (ι i) with hιb_def
  have hιb : ∀ i, constantCoeff (ιb i) = 0 := fun i => constantCoeff_subst_eq_zero hbs hb (hι₀ i)
  have hzero : ∀ j, F.addVia (RingHom.id R) b ιb j = 0 := fun j => by
    have h := congrArg (subst b) (hι j)
    have h0 : subst b (0 : MvPowerSeries (Fin g) R) = 0 := by
      rw [← coe_substAlgHom hbs, map_zero]
    rw [subst_subst₂ (fun i => constantCoeff_X i) hι₀ hbs, h0] at h
    simp only [subst_X hbs] at h
    exact h
  refine ⟨F.addVia (RingHom.id R) a ιb, fun i => constantCoeff_subst₂ (F.constantCoeff_law i)
    ha hιb, fun j J => ?_, fun K _ φ ℓ hℓ k => ?_⟩
  · -- modulo `𝔞`, `F(a, ι(b)) = F(b, ι(b)) = 0`
    have hab' : (fun i => (a i).map (Ideal.Quotient.mk 𝔞)) =
        fun i => (b i).map (Ideal.Quotient.mk 𝔞) := by
      funext i
      ext J
      rw [coeff_map, coeff_map, Ideal.Quotient.eq]
      exact hab i J
    have h := F.map_addVia_of_constantCoeff (RingHom.id R) (Ideal.Quotient.mk 𝔞) ha hιb j
    rw [hab', ← F.map_addVia_of_constantCoeff (RingHom.id R) (Ideal.Quotient.mk 𝔞) hb hιb j,
      hzero j, map_zero] at h
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, h, map_zero]
  · -- `ℓ(F(a, ι(b))) = ℓ(a) + ℓ(ι(b))` and `0 = ℓ(F(b, ι(b))) = ℓ(b) + ℓ(ι(b))`
    have hmap : ∀ c : Fin g → MvPowerSeries τ R, (∀ i, constantCoeff (c i) = 0) →
        ∀ i, constantCoeff ((c i).map φ) = 0 :=
      fun c hc i => by rw [constantCoeff_map, hc, map_zero]
    have hF : ∀ c : Fin g → MvPowerSeries τ R, (∀ i, constantCoeff (c i) = 0) →
        (fun i => (F.addVia (RingHom.id R) c ιb i).map φ) =
          F.addVia φ (fun i => (c i).map φ) fun i => (ιb i).map φ := fun c hc =>
      funext fun i => by rw [F.map_addVia_of_constantCoeff _ _ hc hιb, RingHom.comp_id]
    have h0 := hℓ.subst_addVia (hmap b hb) (hmap ιb hιb) k
    rw [← hF b hb] at h0
    simp only [hzero, map_zero] at h0
    rw [show (fun _ : Fin g => (0 : MvPowerSeries τ K)) = 0 from rfl,
      subst_zero_of_constantCoeff_zero (hℓ.1 k)] at h0
    rw [hF a ha, hℓ.subst_addVia (hmap a ha) (hmap ιb hιb) k]
    linear_combination -h0

variable {F} in
/-- **The Frobenius part of `[p^(r(D-1))]_F`** (`intnorms.tex`, lines 141–147). Suppose `F`
satisfies the Frobenius congruence for `p` and `D`, and let `r ≥ 1` and `q = p^(rD)`. There is a
tuple `Δ` of power series over `R` without constant term and with coefficients in the maximal
ideal such that, for every logarithm `ℓ = ∑ c_I X^I` of `F` and every `I` with some `I_i` not
divisible by `q`, the coefficient of `X^I` in `ℓ(Δ)` is `p^(r(D-1)) c_I`.

Proof: `Δ = H -_F H'` (`exists_formalDifference`), where `H = [p^(r(D-1))]_F(X)` and `H'` keeps
the monomials of `H` in the `X_i^q`. Then `ℓ(H) = p^(r(D-1)) ℓ(X)`, and `ℓ(H')` is a series in
the `X_i^q`. -/
theorem FrobeniusCongruence.exists_natCast_mul_coeff_eq [IsLocalRing R] {p D : ℕ}
    (hF : F.FrobeniusCongruence p D) (hp : p ≠ 0) {r : ℕ} (hr : 1 ≤ r) :
    ∃ Δ : Fin g → MvPowerSeries (Fin g) R, (∀ i, constantCoeff (Δ i) = 0) ∧
      (∀ i J, coeff J (Δ i) ∈ IsLocalRing.maximalIdeal R) ∧
      ∀ (K : Type*) [CommRing K] (φ : R →+* K) (ℓ : Fin g → MvPowerSeries (Fin g) K),
        F.IsLogarithm φ ℓ → ∀ k (I : Fin g →₀ ℕ), (∃ i, ¬ p ^ (r * D) ∣ I i) →
          ((p ^ (r * (D - 1)) : ℕ) : K) * coeff I (ℓ k) =
            coeff I (subst (fun i => (Δ i).map φ) (ℓ k)) := by
  set q := p ^ (r * D)
  have hq : q ≠ 0 := pow_ne_zero _ hp
  set H := F.nsmul (p ^ (r * (D - 1)))
  -- `H'`: the monomials of `H` in the `X_i^q`
  set G : Fin g → MvPowerSeries (Fin g) R := fun j J => coeff (q • J) (H j) with hG_def
  set H' : Fin g → MvPowerSeries (Fin g) R := fun j => expand q hq (G j) with hH'_def
  have hG₀ : ∀ j, constantCoeff (G j) = 0 := fun j => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff (q • 0) (H j) = 0
    rw [smul_zero, coeff_zero_eq_constantCoeff_apply, F.constantCoeff_nsmul]
  have hH'₀ : ∀ j, constantCoeff (H' j) = 0 := fun j => by
    rw [hH'_def, constantCoeff_expand]
    exact hG₀ j
  -- `H ≡ H'` modulo the maximal ideal, by the Frobenius congruence
  have hHH' : ∀ j J, coeff J (H j) - coeff J (H' j) ∈ IsLocalRing.maximalIdeal R := by
    intro j J
    by_cases hJ : ∀ i, q ∣ J i
    · obtain ⟨J', rfl⟩ : ∃ J' : Fin g →₀ ℕ, q • J' = J :=
        ⟨J.mapRange (· / q) (Nat.zero_div q), by ext i; simp [Nat.mul_div_cancel' (hJ i)]⟩
      rw [hH'_def, coeff_expand_smul]
      change coeff (q • J') (H j) - coeff (q • J') (H j) ∈ _
      rw [sub_self]
      exact Ideal.zero_mem _
    · push Not at hJ
      obtain ⟨i, hi⟩ := hJ
      rw [hH'_def, coeff_expand_of_not_dvd _ _ _ hi, sub_zero]
      exact hF r hr j J ⟨i, hi⟩
  obtain ⟨Δ, hΔ₀, hΔ, hΔℓ⟩ := F.exists_formalDifference (IsLocalRing.maximalIdeal R)
    (F.constantCoeff_nsmul _) hH'₀ hHH'
  refine ⟨Δ, hΔ₀, hΔ, fun K _ φ ℓ hℓ k I hI => ?_⟩
  -- `ℓ(H')` is a series in the `X_i^q`
  have hH'ℓ : coeff I (subst (fun i => (H' i).map φ) (ℓ k)) = 0 := by
    have hGs : HasSubst fun i => (G i).map φ := hasSubst_of_constantCoeff_zero fun i => by
      rw [constantCoeff_map, hG₀, map_zero]
    simp only [hH'_def, map_expand]
    rw [← expand_subst q hq hGs]
    obtain ⟨i, hi⟩ := hI
    exact coeff_expand_of_not_dvd _ _ _ hi
  rw [hΔℓ K φ ℓ hℓ k, map_sub, hH'ℓ, sub_zero, hℓ.subst_map_nsmul, map_nsmul, nsmul_eq_mul]

end SectionConjecture.MvFormalGroup
