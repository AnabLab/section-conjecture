import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import SectionConjecture.Standard.BrauerReciprocity.CyclotomicPrimePower
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree

/-!
# Cyclic cyclotomic extensions with prescribed local degrees

J. S. Milne, *Class Field Theory*, version 4.03, Chapter VII, Lemma 7.3 (p. 220): given a number
field `K`, finitely many finite places `v` of `K` and `n ≠ 0`, some cyclic subextension `E/K` of a
cyclotomic extension `K(ζ_N)/K` is totally complex and has local degrees
`[E_w : K_v] = e(w ∣ v) f(w ∣ v)` divisible by `n` at all places `w` above the given `v`.

Milne's proof treats one prime `ℓ` at a time
(`exists_isCyclic_prime_pow_dvd_ramificationIdx_mul_inertiaDeg`) and takes the compositum over the
primes dividing `2n`. The Galois groups of the factors have pairwise coprime orders, so the
compositum is cyclic (`exists_isCyclic_dvd_ramificationIdx_mul_inertiaDeg`).
-/

open IsDedekindDomain NumberField

namespace SectionConjecture.Standard

/-- The product of ramification index and residue degree over `K` grows along a tower
`K ⊆ E₁ ⊆ E`: a divisor of `e(u ∣ v) f(u ∣ v)` at the prime `u` of `E₁` below `w` divides
`e(w ∣ v) f(w ∣ v)`. -/
theorem dvd_ramificationIdx_mul_inertiaDeg_of_dvd_under {K E₁ E : Type} [Field K]
    [NumberField K] [Field E₁] [NumberField E₁] [Field E] [NumberField E] [Algebra K E₁]
    [Algebra K E] [Algebra E₁ E] [IsScalarTower K E₁ E] {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}
    (w : Ideal (𝓞 E)) [w.IsPrime] [w.LiesOver v.asIdeal]
    (h : n ∣ (w.under (𝓞 E₁)).ramificationIdx (𝓞 K) * (w.under (𝓞 E₁)).inertiaDeg (𝓞 K)) :
    n ∣ w.ramificationIdx (𝓞 K) * w.inertiaDeg (𝓞 K) :=
  h.trans (mul_dvd_mul (Ideal.ramificationIdx_below_dvd _ w) (Ideal.inertiaDeg_below_dvd _ w))

/-- Let `K` be a number field, `S` a finite set of finite places of `K`, `ℓ` a prime and `j` a
natural number. There is `a` such that every cyclotomic extension `K(ζ_N)` of level `N` divisible
by `ℓ ^ a` contains a cyclic extension `E` of `K` of `ℓ`-power degree, totally complex if `ℓ = 2`,
with `ℓ ^ j ∣ e(w ∣ v) f(w ∣ v) = [E_w : K_v]` at every prime `w` of `E` above a place `v ∈ S`.

This is the one-prime step of the proof of J. S. Milne, *Class Field Theory*, version 4.03,
Chapter VII, Lemma 7.3 (p. 220). Take `E = K · L(ℓ ^ a)`, where `L(ℓ ^ a) ⊆ ℚ(ζ_{ℓ ^ a})` is the
fixed field of the subgroup of order `ℓ - 1` of `(ℤ/ℓ^a)ˣ` for `ℓ` odd, cyclic of degree
`ℓ ^ (a - 1)`, and `L(2 ^ a) = ℚ(ζ - ζ⁻¹)` for `ℓ = 2`, fixed by `{1, 2 ^ (a - 1) - 1}`, cyclic of
degree `2 ^ (a - 2)` and totally complex for `a ≥ 3`. Then `Gal(E/K)` embeds in
`Gal(L(ℓ ^ a)/ℚ)`. Over a rational prime `p`, the local degree of `L(ℓ ^ a)` is `[L(ℓ^a) : ℚ]` if
`p = ℓ` (total ramification), and otherwise the order of `p` in `(ℤ/ℓ^a)ˣ` modulo a subgroup of
order prime to `ℓ` or of order `2`; both are unbounded powers of `ℓ` as `a` grows, and
`[E_w : K_v] [K_v : ℚ_p]` is a multiple of it. The proof uses two ports from TauCeti: the local
degree bound for subfields of bounded index in cyclotomic extensions of level `ℓ ^ a`
(`IsCyclotomicExtension.eventually_pow_dvd_finrank_adicCompletion_of_finrank_le`), applied to a
cyclic subfield of `ℓ`-power degree and index at most `ℓ`, and for `ℓ = 2` the totally complex
cyclic subfield of index at most `2`
(`TauCeti.NumberField.exists_isTotallyComplex_isCyclic_subextension_prime_pow`). -/
theorem exists_isCyclic_prime_pow_dvd_ramificationIdx_mul_inertiaDeg (K : Type) [Field K]
    [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) {ℓ : ℕ} (hℓ : ℓ.Prime) (j : ℕ) :
    ∃ a : ℕ, ∀ (N : ℕ) (_ : NeZero N), ℓ ^ a ∣ N →
      ∃ E : IntermediateField K (CyclotomicField N K), IsCyclic (E ≃ₐ[K] E) ∧
        (∃ b, Module.finrank K E = ℓ ^ b) ∧ (ℓ = 2 → IsTotallyComplex E) ∧
        ∀ v ∈ S, ∀ (w : Ideal (𝓞 E)) [w.IsPrime] [w.LiesOver v.asIdeal],
          ℓ ^ j ∣ w.ramificationIdx (𝓞 K) * w.inertiaDeg (𝓞 K) := by
  obtain ⟨a, ha⟩ :=
    exists_forall_isCyclic_prime_pow_dvd_ramificationIdx_mul_inertiaDeg K S hℓ j
  refine ⟨a, fun N _ ⟨c, hc⟩ ↦ ?_⟩
  -- The subfield `F = K(ζ_{ℓ ^ a})` of `K(ζ_N)`.
  have hζ := (IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K)).pow (NeZero.pos N)
    (hc.trans (mul_comm _ _))
  have : NeZero (ℓ ^ a) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  let F := IntermediateField.adjoin K {IsCyclotomicExtension.zeta N K (CyclotomicField N K) ^ c}
  have : IsCyclotomicExtension {ℓ ^ a} K F := hζ.intermediateField_adjoin_isCyclotomicExtension K
  obtain ⟨E, hcyc, ⟨b, hb⟩, hcx, hdeg⟩ := ha F
  -- The field `E ⊆ F`, regarded as a subfield of `K(ζ_N)`.
  let e := IntermediateField.liftAlgEquiv E
  let : Algebra E (IntermediateField.lift E) := e.toRingHom.toAlgebra
  have : IsScalarTower K E (IntermediateField.lift E) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  refine ⟨IntermediateField.lift E, isCyclic_of_surjective (AlgEquiv.autCongr e).toMonoidHom
    (AlgEquiv.autCongr e).surjective, ⟨b, e.toLinearEquiv.finrank_eq.symm.trans hb⟩, fun h2 ↦ ?_,
    fun v hv w _ _ ↦ dvd_ramificationIdx_mul_inertiaDeg_of_dvd_under (E₁ := E) (v := v) w
      (hdeg v hv (w.under (𝓞 E)))⟩
  have := hcx h2
  exact isTotallyComplex_of_algebra E _

/-- Let `K` be a number field, `S` a finite set of finite places of `K` and `n ≠ 0`. There is
`a ≠ 0` such that every cyclotomic extension `K(ζ_N)` of level `N` divisible by `a` contains a
cyclic extension `E` of `K`, whose degree has only prime factors dividing `n`, totally complex if
`n` is even, with `n ∣ e(w ∣ v) f(w ∣ v)` at every prime `w` of `E` above a place `v ∈ S`.

J. S. Milne, *Class Field Theory*, version 4.03, Chapter VII, proof of Lemma 7.3 (p. 220): the
compositum of the extensions of `exists_isCyclic_prime_pow_dvd_ramificationIdx_mul_inertiaDeg`
for the primes dividing `n`. -/
theorem exists_isCyclic_dvd_ramificationIdx_mul_inertiaDeg (K : Type) [Field K]
    [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ} (hn : n ≠ 0) :
    ∃ a ≠ 0, ∀ (N : ℕ) (_ : NeZero N), a ∣ N →
      ∃ E : IntermediateField K (CyclotomicField N K), IsCyclic (E ≃ₐ[K] E) ∧
        (∀ p, p.Prime → p ∣ Module.finrank K E → p ∣ n) ∧ (2 ∣ n → IsTotallyComplex E) ∧
        ∀ v ∈ S, ∀ (w : Ideal (𝓞 E)) [w.IsPrime] [w.LiesOver v.asIdeal],
          n ∣ w.ramificationIdx (𝓞 K) * w.inertiaDeg (𝓞 K) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn
  | one =>
    refine ⟨1, one_ne_zero, fun N _ _ ↦ ⟨⊥, ?_, fun p hp hpd ↦ ?_, fun h ↦ ?_,
      fun _ _ _ _ _ ↦ one_dvd _⟩⟩
    · have := IsCyclotomicExtension.isAbelianGalois {N} K (CyclotomicField N K)
      have : Subsingleton (↥(⊥ : IntermediateField K (CyclotomicField N K)) ≃ₐ[K]
          ↥(⊥ : IntermediateField K (CyclotomicField N K))) :=
        (Nat.card_eq_one_iff_unique.1 (by
          rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot])).1
      exact isCyclic_of_subsingleton
    · rw [IntermediateField.finrank_bot] at hpd
      exact absurd (Nat.le_of_dvd one_pos hpd) hp.one_lt.not_ge
    · omega
  | prime_pow ℓ j hℓ hj =>
    obtain ⟨a, ha⟩ := exists_isCyclic_prime_pow_dvd_ramificationIdx_mul_inertiaDeg K S hℓ j
    refine ⟨ℓ ^ a, pow_ne_zero _ hℓ.ne_zero, fun N hN hdvd ↦ ?_⟩
    obtain ⟨E, hcyc, ⟨b, hb⟩, hcx, hdeg⟩ := ha N hN hdvd
    refine ⟨E, hcyc, fun p hp hpd ↦ ?_, fun h2 ↦ hcx ?_, hdeg⟩
    · rw [hb] at hpd
      rw [(Nat.prime_dvd_prime_iff_eq hp hℓ).1 (hp.dvd_of_dvd_pow hpd)]
      exact dvd_pow_self ℓ hj.ne'
    · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).1
        (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨a₁, ha₁, h₁⟩ := iha (by omega)
    obtain ⟨a₂, ha₂, h₂⟩ := ihb (by omega)
    refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, fun N hN hdvd ↦ ?_⟩
    obtain ⟨E₁, hc₁, hp₁, hx₁, hd₁⟩ := h₁ N hN (dvd_of_mul_right_dvd hdvd)
    obtain ⟨E₂, hc₂, hp₂, hx₂, hd₂⟩ := h₂ N hN (dvd_of_mul_left_dvd hdvd)
    have := IsCyclotomicExtension.isAbelianGalois {N} K (CyclotomicField N K)
    -- `Gal(E₁ ⊔ E₂ / K)` embeds in `Gal(E₁/K) × Gal(E₂/K)`, a cyclic group since the orders
    -- `[E₁ : K]` and `[E₂ : K]` are coprime.
    let f := IntermediateField.restrictNormalHomSupProd E₁ E₂
    have hf := IntermediateField.restrictNormalHomSupProd_injective E₁ E₂
    have hcop : (Nat.card (E₁ ≃ₐ[K] E₁)).Coprime (Nat.card (E₂ ≃ₐ[K] E₂)) := by
      rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank]
      exact Nat.coprime_of_dvd fun p hp h₁ h₂ ↦
        hp.ne_one (Nat.dvd_one.1 (hab.gcd_eq_one ▸ Nat.dvd_gcd (hp₁ p hp h₁) (hp₂ p hp h₂)))
    have : IsCyclic ((E₁ ≃ₐ[K] E₁) × (E₂ ≃ₐ[K] E₂)) :=
      Group.isCyclic_prod_iff.2 ⟨hc₁, hc₂, hcop⟩
    refine ⟨E₁ ⊔ E₂, isCyclic_of_injective f hf, fun p hp hpd ↦ ?_, fun h2 ↦ ?_,
      fun v hv w _ _ ↦ hab.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
    · have hdvd : Nat.card (↥(E₁ ⊔ E₂) ≃ₐ[K] ↥(E₁ ⊔ E₂)) ∣
          Nat.card ((E₁ ≃ₐ[K] E₁) × (E₂ ≃ₐ[K] E₂)) :=
        Subgroup.card_dvd_of_injective f hf
      rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
        IsGalois.card_aut_eq_finrank] at hdvd
      rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans hdvd) with h | h
      · exact (hp₁ p hp h).trans (dvd_mul_right a b)
      · exact (hp₂ p hp h).trans (dvd_mul_left b a)
    · rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h | h
      · have := hx₁ h
        let : Algebra E₁ ↥(E₁ ⊔ E₂) := (IntermediateField.inclusion le_sup_left).toAlgebra
        exact isTotallyComplex_of_algebra E₁ ↥(E₁ ⊔ E₂)
      · have := hx₂ h
        let : Algebra E₂ ↥(E₁ ⊔ E₂) := (IntermediateField.inclusion le_sup_right).toAlgebra
        exact isTotallyComplex_of_algebra E₂ ↥(E₁ ⊔ E₂)
    · let : Algebra E₁ ↥(E₁ ⊔ E₂) := (IntermediateField.inclusion le_sup_left).toAlgebra
      have : IsScalarTower K E₁ ↥(E₁ ⊔ E₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      exact dvd_ramificationIdx_mul_inertiaDeg_of_dvd_under (E₁ := E₁) (v := v) w
        (hd₁ v hv (w.under (𝓞 E₁)))
    · let : Algebra E₂ ↥(E₁ ⊔ E₂) := (IntermediateField.inclusion le_sup_right).toAlgebra
      have : IsScalarTower K E₂ ↥(E₁ ⊔ E₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      exact dvd_ramificationIdx_mul_inertiaDeg_of_dvd_under (E₁ := E₂) (v := v) w
        (hd₂ v hv (w.under (𝓞 E₂)))

end SectionConjecture.Standard
