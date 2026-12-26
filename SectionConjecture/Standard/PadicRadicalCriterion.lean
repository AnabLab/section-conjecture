import SectionConjecture.Standard.PadicUnitRoots

/-!
# A radical criterion for prime-to-p divisibility

An algebraic extension of `ℚ_p` containing `μ_{q^∞}` and all `q`-power radicals of `p`
has `q`-divisible multiplicative group, for `q ≠ p`. After separating the `q`-part
of a denominator of the valuation, a power of exponent prime to `q` is a `q`-th
power times a norm-one element. The latter is a `q`-th power by the unit-group
calculation; Bézout's identity then removes the prime-to-`q` exponent.

This is the elementary local-field calculation underlying NSW, *Cohomology of
Number Fields*, second edition, Theorem 10.8.1 and Corollary 10.11.6.
-/

noncomputable section

namespace SectionConjecture.Standard

open OAI.NumberTheory.Transcendence.Arith.Local

variable (p : ℕ) [Fact p.Prime] {F : Type*} [NormedField F] [IsUltrametricDist F]
  [NormedAlgebra ℚ_[p] F] [Algebra.IsAlgebraic ℚ_[p] F]

omit [IsUltrametricDist F] in
/-- Every nonzero element of an algebraic extension of `ℚ_p` has a norm whose positive
integral power is an integral power of `‖p‖`. This follows from the constant coefficient
formula for the spectral norm. -/
theorem exists_norm_pow_eq_zpow {x : F} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ k : ℤ, ‖x‖ ^ n = ‖(p : F)‖ ^ k := by
  let d := (minpoly ℚ_[p] x).natDegree
  let c := (minpoly ℚ_[p] x).coeff 0
  have hi := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x).isIntegral
  have hd : 0 < d := minpoly.natDegree_pos hi
  have hc : c ≠ 0 := minpoly.coeff_zero_ne_zero hi hx
  refine ⟨d, hd, c.valuation, ?_⟩
  have he : ‖x‖ ^ d = ‖c‖ := by
    rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
      one_div]
    exact Real.rpow_inv_natCast_pow (norm_nonneg c) hd.ne'
  rw [he, Padic.norm_eq_zpow_neg_valuation hc, norm_p p F, inv_zpow, zpow_neg]

/-- An algebraic extension of `ℚ_p` containing all `q`-power roots of unity and
`q`-power radicals of `p` has `q`-divisible multiplicative group, for primes `q ≠ p`.
The proof uses the unit-group calculation and the rationality of the valuation. -/
theorem exists_pow_eq_of_prime_pow_radicals {q : ℕ} (hq : q.Prime) (hpq : p ≠ q)
    (hμ : ∀ n : ℕ, ∃ ζ : F, IsPrimitiveRoot ζ (q ^ n))
    (hπ : ∀ n : ℕ, ∃ π : F, π ^ q ^ n = p) {x : F} (hx : x ≠ 0) :
    ∃ y : F, y ^ q = x := by
  obtain ⟨d, hd, k, hk⟩ := exists_norm_pow_eq_zpow p hx
  obtain ⟨c, b, hb, hdcb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' q hq.ne_one
  obtain ⟨π, hπ⟩ := hπ (c + 1)
  have hp0 : (p : F) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p] F), map_ne_zero]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hq.ne_zero)] at hπ
    exact hp0 hπ.symm
  let s := π ^ k
  have hs0 : s ≠ 0 := zpow_ne_zero _ hπ0
  have he : (s ^ q) ^ q ^ c = (π ^ q ^ (c + 1)) ^ k := by
    simp only [s, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    rw [pow_succ]
    ring
  have hn : ‖s ^ q‖ = ‖x ^ b‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero _ hq.ne_zero)).mp
    rw [← norm_pow, he, hπ, norm_zpow, ← hk, norm_pow, ← pow_mul, hdcb, mul_comm b]
  have hu : ‖x ^ b / s ^ q‖ = 1 := by
    rw [norm_div, ← hn, div_self (norm_ne_zero_iff.mpr (pow_ne_zero _ hs0))]
  obtain ⟨u, hu⟩ := exists_pow_eq_of_norm_eq_one p hq hpq hμ hu
  have hxb : (s * u) ^ q = x ^ b := by
    rw [mul_pow, hu, mul_div_cancel₀ _ (pow_ne_zero _ hs0)]
  have hsu0 : s * u ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne_zero] at hxb
    exact pow_ne_zero b hx hxb.symm
  let H := (powMonoidHom q : Fˣ →* Fˣ).range
  have hmem : Units.mk0 x hx ∈ H := by
    apply mem_subgroup_of_coprime_pow_mem H (hq.coprime_iff_not_dvd.mpr hb).symm
    · exact ⟨Units.mk0 (s * u) hsu0, Units.ext hxb⟩
    · exact ⟨Units.mk0 x hx, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, congrArg Units.val hy⟩

end SectionConjecture.Standard
