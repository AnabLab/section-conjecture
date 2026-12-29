import SectionConjecture.Standard.HenselianExtension

/-!
# Detecting an expansion over the original value group

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture* (6 October
2026), a separating edge may require a preliminary cover. A new value of
order ℓ over this cover also gives a value of order ℓ over the original
field, regardless of the index of the preliminary cover.
-/

namespace SectionConjecture.Phase2

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- Suppose `z` has new value over `D` but the value of `z ^ ℓ` comes
from `D`. Take the least positive exponent bringing its value into the
smaller field `E`. This exponent is divisible by ℓ, so a power of `z`
already gives the required expansion over `E`. -/
theorem exists_power_of_new_value (U : ValuationSubring L) {ℓ : ℕ} (hℓ : ℓ.Prime)
    {E D : IntermediateField K L} (hED : E ≤ D) {z : L} (hz : z ^ ℓ ∈ D)
    (hnew : ∀ c ∈ D, U.valuation z ≠ U.valuation c) :
    ∃ r : ℕ, ∃ b ∈ E, U.valuation (z ^ r) ^ ℓ = U.valuation b ∧
      ∀ c ∈ E, U.valuation (z ^ r) ≠ U.valuation c := by
  classical
  have hz0 : z ≠ 0 := fun h ↦ hnew 0 D.zero_mem (congrArg U.valuation h)
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := K) E
  let P (n : ℕ) := 0 < n ∧ ∃ b ∈ E, U.valuation z ^ n = U.valuation b
  have hex : ∃ n : ℕ, P n := by
    obtain ⟨n, hn, b, _, hb⟩ := Standard.exists_valuation_pow_eq (K := E) U hz0
    exact ⟨n, hn, b, b.2, hb⟩
  let n := Nat.find hex
  obtain ⟨hn, b, hb, hval⟩ : P n := Nat.find_spec hex
  have hdvd : ℓ ∣ n := by
    by_contra h
    obtain ⟨s, t, hst⟩ : IsCoprime (n : ℤ) (ℓ : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr h).symm
    apply hnew (b ^ s * (z ^ ℓ) ^ t) (mul_mem (zpow_mem (hED hb) _) (zpow_mem hz _))
    have hu := (map_ne_zero U.valuation).mpr hz0
    calc U.valuation z = U.valuation z ^ (s * (n : ℤ) + t * (ℓ : ℤ)) := by
            rw [hst, zpow_one]
      _ = (U.valuation z ^ n) ^ s * (U.valuation z ^ ℓ) ^ t := by
        rw [zpow_add₀ hu, mul_comm s, mul_comm t, zpow_mul, zpow_mul, zpow_natCast,
          zpow_natCast]
      _ = _ := by rw [hval, map_mul, map_zpow₀, map_zpow₀, map_pow]
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hn : 0 < ℓ * r)
  refine ⟨r, b, hb, ?_, fun c hc he ↦ ?_⟩
  · rw [map_pow, ← pow_mul, mul_comm r, ← hr, hval]
  · have hmin : n ≤ r := Nat.find_min' hex
      ⟨hr0, c, hc, (map_pow U.valuation z r).symm.trans he⟩
    rw [hr] at hmin
    exact (lt_mul_of_one_lt_left hr0 hℓ.one_lt).not_ge hmin

end SectionConjecture.Phase2
