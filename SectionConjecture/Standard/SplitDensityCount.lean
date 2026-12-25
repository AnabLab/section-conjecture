import TauCeti.NumberTheory.Chebotarev.PrimeCounting.SplitsCompletely
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import Mathlib.NumberTheory.PrimeCounting

/-!
# Prime counts over `𝓞 ℚ` as counts of rational primes

TauCeti's natural density of a set of height-one primes of `𝓞 ℚ` counts them by absolute norm.
The absolute norm of `v` is the rational prime `natGenerator v`, and `v ↦ natGenerator v` is a
bijection onto the primes (`Rat.HeightOneSpectrum.primesEquiv`), so these counts are counts of
rational primes `p ≤ N`; for the whole spectrum it is `Nat.primeCounting N`.
-/

namespace SectionConjecture.Standard

open IsDedekindDomain Rat.HeightOneSpectrum
open scoped NumberField

theorem natGenerator_injective :
    Function.Injective (natGenerator : HeightOneSpectrum (𝓞 ℚ) → ℕ) := fun _ _ h ↦
  (primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext h)

/-- The primes of `𝓞 ℚ` of norm at most `N` satisfying a condition on their rational prime are
the rational primes `p ≤ N` satisfying it. -/
theorem primeCount_rat_eq_ncard (Q : (p : ℕ) → p.Prime → Prop) (N : ℕ) :
    TauCeti.primeCount ℚ
        {v : HeightOneSpectrum (𝓞 ℚ) | Q (natGenerator v) (prime_natGenerator v)} N =
      ({p : ℕ | p ≤ N ∧ ∃ hp : p.Prime, Q p hp}.ncard : ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_card]
  have hset : {p : ℕ | p ≤ N ∧ ∃ hp : p.Prime, Q p hp} =
      ((((TauCeti.primesLE ℚ N).filter
        (· ∈ {v : HeightOneSpectrum (𝓞 ℚ) | Q (natGenerator v) (prime_natGenerator v)})).image
          natGenerator : Finset ℕ) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image]
    constructor
    · rintro ⟨hpN, hp, hQ⟩
      obtain ⟨v, hv⟩ := (primesEquiv (R := 𝓞 ℚ)).surjective (⟨p, hp⟩ : Nat.Primes)
      have hvp : natGenerator v = p := congrArg Subtype.val hv
      subst hvp
      refine ⟨v, ⟨?_, hQ⟩, rfl⟩
      rw [TauCeti.mem_normLE_natCast, absNorm_asIdeal]
      exact hpN
    · rintro ⟨v, ⟨hvN, hQ⟩, rfl⟩
      rw [TauCeti.mem_normLE_natCast, absNorm_asIdeal] at hvN
      exact ⟨hvN, prime_natGenerator v, hQ⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ natGenerator_injective]

/-- The number of primes of `𝓞 ℚ` of norm at most `N` is `Nat.primeCounting N`. -/
theorem primeCount_rat_univ (N : ℕ) :
    TauCeti.primeCount ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) N = Nat.primeCounting N := by
  have h := primeCount_rat_eq_ncard (fun _ _ ↦ True) N
  rw [Set.ofPred_true] at h
  rw [h, ← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  congr 3
  ext p
  simp [Nat.mem_primesLE]

end SectionConjecture.Standard
