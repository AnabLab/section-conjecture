import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import SectionConjecture.Ported.TauCeti.NumberField.Cyclotomic.CyclicSubextension
import SectionConjecture.Ported.TauCeti.NumberField.Cyclotomic.LocalDegree

/-!
# Cyclic subextensions of prime power degree in cyclotomic extensions of prime power level

A cyclotomic extension `L/K` of number fields of level `ℓ ^ r`, `r ≥ 2`, contains a cyclic extension
`E/K` of `ℓ`-power degree with `[L : E] ≤ ℓ`, totally complex if `ℓ = 2`
(`exists_isCyclic_finrank_eq_prime_pow_finrank_le`). Since the index `[L : E]` is bounded
independently of `r`, the local degrees of `E/K` at finitely many given finite places are divisible
by any given power of `ℓ` once `r` is large
(`exists_forall_isCyclic_prime_pow_dvd_ramificationIdx_mul_inertiaDeg`).

## Reference

* J. S. Milne, *Class Field Theory*, version 4.03, Chapter VII, Lemma 7.3 (p. 220).
-/

open IsDedekindDomain NumberField

namespace SectionConjecture.Standard

/-- A finite Galois extension `L/K` with cyclic Galois group of exponent dividing `ℓ ^ m * d`,
where `ℓ` is a prime and `d ≠ 0`, contains a cyclic extension `E` of `K` of `ℓ`-power degree with
`[L : E] ≤ d`: the fixed field of the automorphisms `σ` with `σ ^ d = 1`. -/
theorem exists_isCyclic_finrank_eq_prime_pow_of_pow_eq_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {ℓ : ℕ}
    (hℓ : ℓ.Prime) {m d : ℕ} (hd : d ≠ 0) (h : ∀ σ : L ≃ₐ[K] L, σ ^ (ℓ ^ m * d) = 1) :
    ∃ E : IntermediateField K L, IsCyclic (E ≃ₐ[K] E) ∧
      (∃ b, Module.finrank K E = ℓ ^ b) ∧ Module.finrank E L ≤ d := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let : CommGroup (L ≃ₐ[K] L) := IsCyclic.commGroup
  let H : Subgroup (L ≃ₐ[K] L) := (powMonoidHom d : (L ≃ₐ[K] L) →* (L ≃ₐ[K] L)).ker
  have hH (σ : L ≃ₐ[K] L) : σ ∈ H ↔ σ ^ d = 1 := Iff.rfl
  let e := IsGalois.normalAutEquivQuotient H
  have : IsCyclic ((L ≃ₐ[K] L) ⧸ H) :=
    isCyclic_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  refine ⟨IntermediateField.fixedField H, isCyclic_of_surjective e.toMonoidHom e.surjective, ?_, ?_⟩
  · have hp : IsPGroup ℓ ((L ≃ₐ[K] L) ⧸ H) := fun q ↦ by
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨m, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hH, ← pow_mul, h]
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hp
    exact ⟨b, by rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr e.toEquiv, hb]⟩
  · rw [IntermediateField.finrank_fixedField_eq_card]
    have : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
    refine le_trans (le_of_eq ?_) (IsCyclic.card_pow_eq_one_le (α := L ≃ₐ[K] L)
      (Nat.pos_of_ne_zero hd))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg _ (Finset.filter_congr fun σ _ ↦ hH σ)

/-- Let `L/K` be a cyclotomic extension of a number field `K` of level `ℓ ^ r`, where `ℓ` is a
prime and `r ≥ 2`. Then `L` contains a cyclic extension `E` of `K` of `ℓ`-power degree with
`[L : E] ≤ ℓ`, totally complex if `ℓ = 2`.

J. S. Milne, *Class Field Theory*, version 4.03, Chapter VII, proof of Lemma 7.3 (p. 220). For `ℓ`
odd, `Gal(L/K)` embeds in the cyclic group `(ℤ/ℓ^r)ˣ` of order `ℓ ^ (r - 1) (ℓ - 1)`, and `E` is the
fixed field of the elements of order dividing `ℓ - 1`. For `ℓ = 2` the field `E` is the one of
`TauCeti.NumberField.exists_isTotallyComplex_isCyclic_subextension_prime_pow`, and its degree
divides the order `2 ^ (r - 1)` of `(ℤ/2^r)ˣ`. -/
theorem exists_isCyclic_finrank_eq_prime_pow_finrank_le (K L : Type*) [Field K] [NumberField K]
    [Field L] [Algebra K L] {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : 2 ≤ r)
    [IsCyclotomicExtension {ℓ ^ r} K L] :
    ∃ E : IntermediateField K L, IsCyclic (E ≃ₐ[K] E) ∧ (∃ b, Module.finrank K E = ℓ ^ b) ∧
      Module.finrank E L ≤ ℓ ∧ (ℓ = 2 → IsTotallyComplex E) := by
  have : NeZero (ℓ ^ r) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {ℓ ^ r} K L
  have : IsGalois K L := IsCyclotomicExtension.isGalois {ℓ ^ r} K L
  have hζ := IsCyclotomicExtension.zeta_spec (ℓ ^ r) K L
  have hinj := hζ.autToPow_injective K
  have hcard : Nat.card (ZMod (ℓ ^ r))ˣ = ℓ ^ (r - 1) * (ℓ - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hℓ (by omega)]
  by_cases h2 : ℓ = 2
  · subst h2
    obtain ⟨E, _, hcyc, hdeg, hcx⟩ :=
      TauCeti.NumberField.exists_isTotallyComplex_isCyclic_subextension_prime_pow K L hℓ
        (r := r) (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos hr))
    refine ⟨E, hcyc, ?_, hdeg, fun _ ↦ hcx⟩
    have hdvd : Module.finrank K E ∣ 2 ^ (r - 1) := by
      refine (Dvd.intro _ (Module.finrank_mul_finrank K E L)).trans ?_
      have h := Subgroup.card_dvd_of_injective _ hinj
      rwa [hcard, IsGalois.card_aut_eq_finrank, Nat.add_one_sub_one, mul_one] at h
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hℓ).1 hdvd
    exact ⟨b, hb⟩
  · have : IsCyclic (ZMod (ℓ ^ r))ˣ := ZMod.isCyclic_units_of_prime_pow ℓ hℓ h2 r
    have : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_injective _ hinj
    obtain ⟨E, hcyc, hb, hdeg⟩ := exists_isCyclic_finrank_eq_prime_pow_of_pow_eq_one
      (K := K) (L := L) hℓ (m := r - 1) (d := ℓ - 1) (Nat.sub_ne_zero_of_lt hℓ.one_lt)
      fun σ ↦ hinj (by rw [map_pow, map_one, ← hcard, pow_card_eq_one'])
    exact ⟨E, hcyc, hb, hdeg.trans (Nat.sub_le _ _), fun h ↦ absurd h h2⟩

/-- Let `K` be a number field, `S` a finite set of finite places of `K`, `ℓ` a prime and `j` a
natural number. There is `a` such that every cyclotomic extension `F/K` of level `ℓ ^ a` contains
a cyclic extension `E` of `K` of `ℓ`-power degree, totally complex if `ℓ = 2`, with
`ℓ ^ j ∣ e(w ∣ v) f(w ∣ v)` at every prime `w` of `E` above a place `v ∈ S`.

J. S. Milne, *Class Field Theory*, version 4.03, Chapter VII, proof of Lemma 7.3 (p. 220). The
field `E` of `exists_isCyclic_finrank_eq_prime_pow_finrank_le` has index at most `ℓ` in `F`, so
`IsCyclotomicExtension.eventually_pow_dvd_finrank_adicCompletion_of_finrank_le` applies to it. -/
theorem exists_forall_isCyclic_prime_pow_dvd_ramificationIdx_mul_inertiaDeg (K : Type) [Field K]
    [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) {ℓ : ℕ} (hℓ : ℓ.Prime) (j : ℕ) :
    ∃ a : ℕ, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [IsCyclotomicExtension {ℓ ^ a} K F],
      ∃ E : IntermediateField K F, IsCyclic (E ≃ₐ[K] E) ∧
        (∃ b, Module.finrank K E = ℓ ^ b) ∧ (ℓ = 2 → IsTotallyComplex E) ∧
        ∀ v ∈ S, ∀ (w : Ideal (𝓞 E)) [w.IsPrime] [w.LiesOver v.asIdeal],
          ℓ ^ j ∣ w.ramificationIdx (𝓞 K) * w.inertiaDeg (𝓞 K) := by
  obtain ⟨a, ha, h2⟩ := (((Filter.eventually_all_finset S).2 fun v _ ↦
    IsCyclotomicExtension.eventually_pow_dvd_finrank_adicCompletion_of_finrank_le.{0}
      hℓ j ℓ v).and (Filter.eventually_ge_atTop 2)).exists
  refine ⟨a, fun F _ _ _ _ ↦ ?_⟩
  obtain ⟨E, hcyc, hb, hdeg, hcx⟩ := exists_isCyclic_finrank_eq_prime_pow_finrank_le K F hℓ h2
  refine ⟨E, hcyc, hb, hcx, fun v hv w _ _ ↦ ?_⟩
  let w' : HeightOneSpectrum (𝓞 E) :=
    ⟨w, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot w⟩
  have : w'.asIdeal.LiesOver v.asIdeal := ‹w.LiesOver v.asIdeal›
  have : Finite (𝓞 E ⧸ w'.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w'.ne_bot
  have := ha v hv F E hdeg w'
  rwa [HeightOneSpectrum.finrank_adicCompletion] at this

end SectionConjecture.Standard
