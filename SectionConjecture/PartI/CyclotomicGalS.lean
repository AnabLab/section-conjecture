import SectionConjecture.PartI.HermiteMinkowski
import SectionConjecture.Standard.SpreadingOut
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# The finite set `S` and the cyclotomic character on `G_{K,S}`

Item #1029 of the Theorem 5.1 work list (#557), item 11 of the assembly sketch (#719). Draft §5
(splitglobal.tex l.88–108) works with `G_{K,S}` for a finite set `S` that contains `p`, the
given finite set `S₀`, and the residue characteristics of the places of bad reduction of `X`.

* `exists_goodReductionSet`: such a finite `S` exists, in the form of the hypotheses `hpS`,
  `hS₀` and `hgood` of `exists_abelianSplitting` and `ramKernel_le_ker_outerGK`. This follows from
  spreading out (`SmoothProjCurve.exists_finset_hasGoodReduction`), since a valuation subring
  `W` of an extension `L/K` and `W ∩ K` have the same residue characteristic
  (`ringChar_residueField_comap`).
* `ramKernel_le_ker_cyclotomicCharacter`: for `p ∈ S`, the cyclotomic character kills
  `ramKernel K Kb S`. An inertia element at a place of residue characteristic `ℓ ≠ p` fixes the
  `p`-power roots of unity, since these stay distinct in the residue field, and the kernel is
  closed.
* `cyclotomicGalS`: the cyclotomic character on `G_{K,S}`, with `cyclotomicGalS_mk` the
  property `hcyc` of the later statements for `π = QuotientGroup.mk' (ramKernel K Kb S)`, and
  `continuous_cyclotomicGalS`.
-/

noncomputable section

namespace SectionConjecture

open PartI (GalS ramKernel inertiaOutside)

section Residue

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The inclusion `W ∩ K → W` of valuation subrings, a local ring map. -/
def comapValuationSubringHom (W : ValuationSubring L) :
    W.comap (algebraMap K L) →+* W :=
  ((algebraMap K L).comp (W.comap (algebraMap K L)).subtype).codRestrict W.toSubring
    fun x => x.2

instance (W : ValuationSubring L) : IsLocalHom (comapValuationSubringHom (K := K) W) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp ha
  have hb' : algebraMap K L a * b = 1 := congrArg Subtype.val hb
  have ha0 : (a : K) ≠ 0 := by
    rintro h
    rw [h, map_zero, zero_mul] at hb'
    exact zero_ne_one hb'
  have hinv : (algebraMap K L) (a : K)⁻¹ ∈ W := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right hb']
    exact b.2
  exact IsUnit.of_mul_eq_one (b := ⟨(a : K)⁻¹, hinv⟩) (Subtype.ext (mul_inv_cancel₀ ha0))

/-- A valuation subring `W` of `L` and `W ∩ K` have the same residue characteristic. -/
theorem ringChar_residueField_comap (W : ValuationSubring L) :
    ringChar (IsLocalRing.ResidueField (W.comap (algebraMap K L))) =
      ringChar (IsLocalRing.ResidueField W) := by
  have := RingHom.charP (IsLocalRing.ResidueField.map (comapValuationSubringHom (K := K) W))
    (IsLocalRing.ResidueField.map (comapValuationSubringHom W)).injective
    (ringChar (IsLocalRing.ResidueField W))
  exact ringChar.eq _ _

/-- **The finite set `S`** (draft §5, splitglobal.tex l.88–106): for a smooth projective curve
`X` over a number field `K`, a prime `p` and a finite set `S₀` of primes, there is a finite set
`S` of natural numbers that contains `p` and `S₀`, such that `X` has good reduction at every
valuation subring `W ∩ K` of `K`, for `W` a valuation subring of an extension `L` of `K` whose
residue characteristic is not in `S`. With `L = Kbar K F` these are the hypotheses `hpS`, `hS₀`
and `hgood` of `exists_abelianSplitting` and `ramKernel_le_ker_outerGK`. -/
theorem exists_goodReductionSet {K : Type} [Field K] [NumberField K] (X : SmoothProjCurve K)
    (L : Type*) [Field L] [Algebra K L] (p : ℕ) (S₀ : Finset Nat.Primes) :
    ∃ S : Set ℕ, S.Finite ∧ p ∈ S ∧ (∀ q ∈ S₀, (q : ℕ) ∈ S) ∧
      ∀ W : ValuationSubring L, ringChar (IsLocalRing.ResidueField W) ∉ S →
        X.HasGoodReduction (W.comap (algebraMap K L)) := by
  obtain ⟨T, hT⟩ := X.exists_finset_hasGoodReduction
  refine ⟨insert p ((T : Set ℕ) ∪ (fun q : Nat.Primes => (q : ℕ)) '' (S₀ : Set Nat.Primes)),
    ((T.finite_toSet.union (S₀.finite_toSet.image _)).insert p), Set.mem_insert _ _,
    fun q hq => Or.inr (Or.inr ⟨q, hq, rfl⟩), fun W hW => hT _ ?_⟩
  rw [ringChar_residueField_comap]
  exact fun h => hW (Or.inr (Or.inl h))

end Residue

section Cyclotomic

variable (K Kb : Type*) [Field K] [Field Kb] [Algebra K Kb] (p : ℕ) [Fact p.Prime]

/-- An automorphism fixing all `p`-power roots of unity has trivial cyclotomic character. -/
theorem cyclotomicCharacter_eq_one_of_forall {g : Kb ≃+* Kb}
    (hg : ∀ (n : ℕ) (t : Kb), t ^ p ^ n = 1 → g t = t) : cyclotomicCharacter Kb p g = 1 := by
  by_cases H : ∀ i : ℕ, ∃ ζ : Kb, IsPrimitiveRoot ζ (p ^ i)
  · have _ (i : ℕ) : HasEnoughRootsOfUnity Kb (p ^ i) := ⟨H i, rootsOfUnity.isCyclic _ _⟩
    refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)
    rw [cyclotomicCharacter.toZModPow, Units.val_one, map_one]
    have hc := modularCyclotomicCharacter.unique Kb
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity Kb (p ^ n)) g (c := 1) fun t ht => by
        have ht' : t ^ p ^ n = 1 := (mem_rootsOfUnity _ _).mp ht
        rw [hg n t (by rw [← Units.val_pow_eq_pow_val, ht', Units.val_one]),
          ZMod.val_one_eq_one_mod, ← Units.val_pow_eq_pow_val, ← pow_mod_orderOf t (1 % p ^ n),
          Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one ht'), pow_mod_orderOf, pow_one]
    rw [← hc]
  · simp only [cyclotomicCharacter, cyclotomicCharacter.toFun, dite_eq_right H]
    rfl

variable {K Kb p} in
/-- **Inertia away from `p` fixes the `p`-power roots of unity**: they stay distinct in a
residue field of characteristic `≠ p`. -/
theorem inertia_fix_rootOfUnity {W : ValuationSubring Kb}
    (hW : ringChar (IsLocalRing.ResidueField W) ≠ p) {τ : W.decompositionSubgroup K}
    (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W) {n : ℕ} {t : Kb} (ht : t ^ p ^ n = 1) :
    (τ : Kb ≃ₐ[K] Kb) t = t := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at ht
    exact zero_ne_one ht
  -- A root of unity `s` lies in `W`.
  have hmem {s : Kb} (hs : s ^ p ^ n = 1) : s ∈ W := by
    rcases W.mem_or_inv_mem s with h | h
    · exact h
    · have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      have : s = s⁻¹ ^ (p ^ n - 1) := by
        have hs0 : s ≠ 0 := by
          rintro rfl
          rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hs
          exact zero_ne_one hs
        rw [inv_pow]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_succ', Nat.sub_add_cancel hpn, hs]
      rw [this]
      exact pow_mem h _
  set σ : Kb ≃ₐ[K] Kb := τ.1
  set u := σ t * t⁻¹ with hu
  have hun : u ^ p ^ n = 1 := by
    rw [hu, mul_pow, ← map_pow, ht, map_one, inv_pow, ht, inv_one, mul_one]
  -- `u` reduces to `1`.
  have hres : IsLocalRing.residue W ⟨u, hmem hun⟩ = 1 := by
    have hτ' : ∀ x : IsLocalRing.ResidueField W, τ • x = x := fun x =>
      congrArg (fun f : IsLocalRing.ResidueField W ≃+* IsLocalRing.ResidueField W => f x) hτ
    have htW : t ∈ W := hmem ht
    have htiW : t⁻¹ ∈ W := hmem (by rw [inv_pow, ht, inv_one])
    have h1 : (⟨u, hmem hun⟩ : W) = (τ • (⟨t, htW⟩ : W)) * ⟨t⁻¹, htiW⟩ := rfl
    have h2 : (⟨t, htW⟩ : W) * ⟨t⁻¹, htiW⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ht0)
    rw [h1, map_mul, IsLocalRing.ResidueField.residue_smul, hτ', ← map_mul, h2, map_one]
  by_contra hne
  have hu1 : u ≠ 1 := by
    intro h
    apply hne
    rw [hu, mul_inv_eq_one₀ ht0] at h
    exact h
  -- Otherwise `u` is a primitive `m`-th root of unity for some `1 < m ∣ p ^ n`.
  set m := orderOf u
  have hm : m ∣ p ^ n := orderOf_dvd_of_pow_eq_one hun
  have hm0 : m ≠ 0 := fun h => pow_ne_zero n (Fact.out : p.Prime).ne_zero (Nat.eq_zero_of_zero_dvd
    (h ▸ hm))
  have hm1 : 1 < m := by
    have : m ≠ 1 := fun h => hu1 (orderOf_eq_one_iff.mp h)
    omega
  have hprim : IsPrimitiveRoot u m := IsPrimitiveRoot.orderOf u
  have hsum : ∑ i ∈ Finset.range m, u ^ i = 0 := hprim.geom_sum_eq_zero hm1
  have hsumW : ∑ i ∈ Finset.range m, (⟨u, hmem hun⟩ : W) ^ i = 0 := by
    apply Subtype.ext
    simpa using hsum
  have hchar : ((m : ℕ) : IsLocalRing.ResidueField W) = 0 := by
    have := congrArg (IsLocalRing.residue W) hsumW
    rw [map_sum, map_zero] at this
    simpa only [map_pow, hres, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] using this
  have hdvd : ringChar (IsLocalRing.ResidueField W) ∣ p ^ n :=
    ((ringChar.spec _ m).mp hchar).trans hm
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField W)
      (ringChar (IsLocalRing.ResidueField W)) with h | h
  · exact hW ((Nat.prime_dvd_prime_iff_eq h (Fact.out : p.Prime)).mp (h.dvd_of_dvd_pow hdvd))
  · rw [h] at hdvd
    exact pow_ne_zero n (Fact.out : p.Prime).ne_zero (Nat.eq_zero_of_zero_dvd hdvd)

/-- The cyclotomic character of `Gal(Kb/K)`. -/
abbrev galCyclotomic : Gal(Kb/K) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter Kb p).comp (MulSemiringAction.toRingAut Gal(Kb/K) Kb)

/-- **The cyclotomic character is unramified outside `S ∋ p`**: it kills the inertia groups at
the places of residue characteristic outside `S`, hence `ramKernel K Kb S`. -/
theorem ramKernel_le_ker_cyclotomicCharacter (S : Set ℕ) (hpS : p ∈ S) :
    ramKernel K Kb S ≤ (galCyclotomic K Kb p).ker := by
  have hcl : IsClosed ((galCyclotomic K Kb p).ker : Set Gal(Kb/K)) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage (cyclotomicCharacter.continuous p K Kb)
  refine Subgroup.topologicalClosure_minimal _ ?_ hcl
  refine Subgroup.normalClosure_le_normal ?_
  rintro σ ⟨W, hW, τ, hτ, rfl⟩
  exact cyclotomicCharacter_eq_one_of_forall Kb p fun n t ht =>
    inertia_fix_rootOfUnity (fun h => hW (h ▸ hpS)) hτ ht

/-- **The cyclotomic character on `G_{K,S}`** (draft §5), for `p ∈ S`: the descent of the
cyclotomic character of `Gal(Kb/K)` along `Gal(Kb/K) → G_{K,S}`
(`ramKernel_le_ker_cyclotomicCharacter`). -/
def cyclotomicGalS (S : Set ℕ) (hpS : p ∈ S) : GalS K Kb S →* ℤ_[p]ˣ :=
  QuotientGroup.lift _ (galCyclotomic K Kb p) (ramKernel_le_ker_cyclotomicCharacter K Kb p S hpS)

/-- **The property `hcyc`**: on `Gal(Kb/K)`, `cyclotomicGalS` is the cyclotomic character, for
`π = QuotientGroup.mk' (ramKernel K Kb S)`. -/
theorem cyclotomicGalS_mk (S : Set ℕ) (hpS : p ∈ S) :
    ∀ g : Gal(Kb/K), cyclotomicGalS K Kb p S hpS (QuotientGroup.mk' (ramKernel K Kb S) g) =
      cyclotomicCharacter Kb p g.toRingEquiv :=
  fun _ => rfl

theorem continuous_cyclotomicGalS (S : Set ℕ) (hpS : p ∈ S) :
    Continuous (cyclotomicGalS K Kb p S hpS) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (cyclotomicCharacter.continuous p K Kb)

end Cyclotomic

end SectionConjecture
