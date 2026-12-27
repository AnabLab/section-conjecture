/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.Standard.CyclotomicClassNumber.Cyclotomic
import SectionConjecture.Standard.CyclotomicClassNumber.ResidueBound

/-!
# Lower bounds for the class number of `ℚ(ζ_{p^(k+1)})`

We combine the CM class number inequality (`div_le_classNumber`), the upper bound for the
residue of `ζ_{K⁺}` (`residue_maximalRealSubfield_le`) and Estermann's lower bound for the
residue of `ζ_K` (`residue_ge`) into an explicit lower bound for `h_K`
(`classNumber_ge`), and prove the elementary growth estimate (`growth`) that makes this bound
tend to infinity.
-/

open NumberField NumberField.InfinitePlace Complex Metric DirichletCharacter

namespace SectionConjecture.Standard.CyclotomicClassNumber

/-- A numerical bound: `log (6/5) ≥ 1/6`. -/
lemma log_six_fifths_ge : 1 / 6 ≤ Real.log (6 / 5) := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
  norm_num at this ⊢
  linarith

/-- A numerical bound: `16 log (101/100) ≤ log (6/5)`. -/
lemma log_ratio_le : Real.log (101 / 100) ≤ Real.log (6 / 5) / 16 := by
  rw [le_div_iff₀ (by norm_num), mul_comm, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
    ← Real.log_pow]
  exact Real.log_le_log (by norm_num) (by norm_num)

/-- The choice of the truncation parameter in Estermann's argument. -/
lemma exists_trunc {x : ℝ} (hx : 1 ≤ x) : ∃ K : ℕ, x * (5 / 6 : ℝ) ^ K ≤ 1 ∧
    (K : ℝ) * (101 / 100 : ℝ) ^ K ≤ 98 * x ^ (1 / 8 : ℝ) := by
  have hl6 := log_six_fifths_ge
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  set y := Real.log x / Real.log (6 / 5) with hy
  have hy0 : 0 ≤ y := div_nonneg hlx (by linarith)
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · have hK : y ≤ ⌈y⌉₊ := Nat.le_ceil y
    have h1 : x ≤ (6 / 5 : ℝ) ^ ⌈y⌉₊ := by
      rw [← Real.rpow_natCast, ← Real.exp_log (by linarith : (0 : ℝ) < x),
        Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      rw [hy, div_le_iff₀ (by linarith)] at hK
      linarith
    rw [div_pow, mul_div_assoc', div_le_one (by positivity)]
    calc x * 5 ^ ⌈y⌉₊ ≤ (6 / 5 : ℝ) ^ ⌈y⌉₊ * 5 ^ ⌈y⌉₊ := by gcongr
      _ = 6 ^ ⌈y⌉₊ := by rw [← mul_pow]; norm_num
  · have hK : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
    have hx16 : 1 ≤ x ^ (1 / 16 : ℝ) := Real.one_le_rpow hx (by norm_num)
    -- the power
    have hpow : (101 / 100 : ℝ) ^ ⌈y⌉₊ ≤ 101 / 100 * x ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by norm_num : (0 : ℝ) < 101 / 100),
        ← Real.exp_add, Real.exp_log (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      have hl : 0 ≤ Real.log (101 / 100) := Real.log_nonneg (by norm_num)
      have h1 : Real.log (101 / 100) * ⌈y⌉₊ ≤ Real.log (101 / 100) * (y + 1) :=
        mul_le_mul_of_nonneg_left hK.le hl
      have h2 : Real.log (101 / 100) * y ≤ Real.log x * (1 / 16) := by
        rw [hy, mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith [log_ratio_le]
      linarith
    -- the factor `K`
    have hlog : Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by
      have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (show (0 : ℝ) < 1 / 16 by norm_num)
      linarith [this, show x ^ (1 / 16 : ℝ) / (1 / 16) = 16 * x ^ (1 / 16 : ℝ) by ring]
    have hKle : (⌈y⌉₊ : ℝ) ≤ 97 * x ^ (1 / 16 : ℝ) := by
      have : y ≤ 6 * Real.log x := by
        rw [hy, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have h8 : x ^ (1 / 8 : ℝ) = x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc (⌈y⌉₊ : ℝ) * (101 / 100 : ℝ) ^ ⌈y⌉₊
        ≤ (97 * x ^ (1 / 16 : ℝ)) * (101 / 100 * x ^ (1 / 16 : ℝ)) := by
          gcongr
      _ ≤ 98 * x ^ (1 / 8 : ℝ) := by rw [h8]; nlinarith


/-- The disc `|s - 2| < 2` lies in the half-plane `Re s > 0`. -/
lemma ball_subset_re_pos : ball (2 : ℂ) 2 ⊆ {s : ℂ | 0 < s.re} := by
  intro s hs
  rw [mem_ball, dist_eq] at hs
  have := Complex.abs_re_le_norm (s - 2)
  rw [Complex.sub_re, abs_le] at this
  simp only [Set.mem_ofPred_eq]
  norm_num at this
  linarith [this.1]

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K]

include hp in
/-- **Lower bound for the residue of `ζ_K`**, for the `p ^ (k + 1)`-th cyclotomic field `K`,
given a point `σ ∈ [99/100, 1)` where `Re (s - 1) ζ_K(s)` is nonnegative. -/
theorem residue_ge {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 2 ≤ a i) (hm : m ≤ Module.finrank ℚ K)
    (heq : ∀ s : ℂ, 1 < s.re → cycPhi p k a s = (s - 1) * dedekindZeta K s)
    {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ s ∈ sphere (2 : ℂ) (3 / 2), ‖LFunctionTrivChar₁ (p ^ (k + 1)) s‖ ≤ C)
    {σ : ℝ} (hσ1 : 99 / 100 ≤ σ) (hσ2 : σ < 1) (hre : 0 ≤ (cycPhi p k a σ).re) :
    (48 * (C * (28 * (p ^ (k + 1) : ℕ)) ^ (p ^ (k + 1)).totient)) ^ (-(1 / 8 : ℝ)) /
      (2 * (98 + 1 / (1 - σ))) ≤ dedekindZeta_residue K := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set N := (p ^ (k + 1)).totient
  have hN : Module.finrank ℚ K = N := IsCyclotomicExtension.Rat.finrank (p ^ (k + 1)) K
  have hq : (1 : ℝ) ≤ (p ^ (k + 1) : ℕ) := by exact_mod_cast NeZero.one_le
  set M := C * (28 * (p ^ (k + 1) : ℕ)) ^ N with hMdef
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ (by linarith))
  set x := 48 * M with hx
  have hx1 : 1 ≤ x := by linarith
  set A := 1 / (1 - σ) with hA
  have hA0 : 0 < A := by rw [hA]; exact one_div_pos.mpr (by linarith)
  set κ := dedekindZeta_residue K
  have hκ0 : 0 < κ := dedekindZeta_residue_pos K
  have hx8 : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hxneg : x ^ (-(1 / 8 : ℝ)) = 1 / x ^ (1 / 8 : ℝ) := by
    rw [Real.rpow_neg (by linarith)]
    exact (one_div _).symm
  rw [hxneg, div_div, div_le_iff₀ (by positivity)]
  by_cases hκM : κ ≤ M
  · obtain ⟨T, hT1, hT2⟩ := exists_trunc hx1
    have hbound : ∀ s ∈ sphere (2 : ℂ) (3 / 2), ‖cycPhi p k a s‖ ≤ M := by
      intro s hs
      refine (norm_cycPhi_le ha hC1 hC hs).trans ?_
      rw [hMdef]
      have : (4 : ℝ) ^ m ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) (hN ▸ hm)
      calc (4 : ℝ) ^ m * C * (7 * (p ^ (k + 1) : ℕ)) ^ N
          ≤ 4 ^ N * C * (7 * (p ^ (k + 1) : ℕ)) ^ N := by gcongr
        _ = C * (28 * ((p ^ (k + 1) : ℕ) : ℝ)) ^ N := by
          rw [show (28 : ℝ) = 4 * 7 by norm_num, mul_pow, mul_pow, mul_pow]; ring
    have hmain := le_residue_mul (f := idealCount K) (Φ := cycPhi p k a) (κ := κ)
      (idealCount_nonneg K) (idealCount_one K).ge (fun s hs => LSeriesSummable_idealCount K hs)
      ((differentiableOn_cycPhi ha).mono ball_subset_re_pos)
      (fun s hs => by rw [heq s hs, dedekindZeta_eq_LSeries])
      (cycPhi_one K ha heq) hM1 (by rw [abs_of_pos hκ0]; exact hκM) hbound
      (by linarith) hσ2 hre (K := T) (by linarith)
    have hpow : (2 - σ) ^ T ≤ (101 / 100 : ℝ) ^ T :=
      pow_le_pow_left₀ (by linarith) (by linarith) T
    have h1 : (T : ℝ) * (2 - σ) ^ T ≤ 98 * x ^ (1 / 8 : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg T)).trans hT2
    rw [← hA] at hmain
    have h2 : (T : ℝ) * (2 - σ) ^ T + A ≤ (98 + A) * x ^ (1 / 8 : ℝ) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hκ0.le
    nlinarith
  · push Not at hκM
    have : 1 ≤ κ * x ^ (1 / 8 : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith) hx8
    nlinarith


open Filter Topology in
/-- An exponential beats a linear function. -/
lemma eventually_linear_le_pow {r : ℝ} (hr : 1 < r) (D L : ℝ) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, D * (1 + (j + 2) * L) ≤ r ^ j := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h2 : Tendsto (fun n : ℕ => (r ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hr)
  have h3 : Tendsto (fun n : ℕ => D * (1 + 2 * L) * (r ^ n)⁻¹ + D * L * ((n : ℝ) ^ 1 / r ^ n))
      atTop (𝓝 0) := by
    simpa using (h2.const_mul (D * (1 + 2 * L))).add (h1.const_mul (D * L))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (h3.eventually (gt_mem_nhds one_pos))
  refine ⟨j₀, fun j hj => ?_⟩
  have := hj₀ j hj
  have hrj : 0 < r ^ j := pow_pos (by linarith) j
  rw [pow_one] at this
  have h4 : D * (1 + 2 * L) * (r ^ j)⁻¹ + D * L * ((j : ℝ) / r ^ j) =
      D * (1 + (j + 2) * L) / r ^ j := by
    field_simp
    ring
  rw [h4, div_lt_one hrj] at this
  exact this.le


/-- Exchanging a real and a natural power. -/
lemma rpow_pow_eq {y : ℝ} (hy : 0 < y) (a : ℝ) (n : ℕ) :
    (y ^ n) ^ a = (y ^ a) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_mul hy.le,
    mul_comm]

/-- **The final growth estimate.** -/
lemma growth {P : ℝ} (hP : 2 ≤ P) {C A : ℝ} (hC : 1 ≤ C) (hA : 0 < A) (B : ℝ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, k ≤ n →
      B < (48 * (C * (28 * P ^ (k + 1)) ^ (2 * n))) ^ (-(1 / 8 : ℝ)) / (2 * (98 + A)) *
        (P ^ (2 * n * k)) ^ (1 / 4 : ℝ) /
          ((2 * Real.pi) ^ n * (2 * (1 + Real.log (P ^ (k + 1)))) ^ n) := by
  have hP0 : 0 < P := by linarith
  set L := Real.log P with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set r := P ^ (1 / 4 : ℝ) with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by linarith) (by norm_num)
  set D := 8 * Real.pi * (28 : ℝ) ^ (1 / 4 : ℝ) with hD
  obtain ⟨j₀, hj₀⟩ := eventually_linear_le_pow hr1 D L
  set c₀ := (48 * C) ^ (-(1 / 8 : ℝ)) / (2 * (98 + A)) with hc₀
  have hc₀0 : 0 < c₀ := div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
  refine ⟨max (j₀ + 1) (⌈B / c₀⌉₊ + 1), fun k hk n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j₀ ≤ j := by omega
  have hBk : B / c₀ < (j + 1 : ℕ) := by
    have := Nat.le_ceil (B / c₀)
    have : (⌈B / c₀⌉₊ : ℝ) + 1 ≤ (j + 1 : ℕ) := by exact_mod_cast (le_of_max_le_right hk)
    linarith
  set y := 28 * P ^ (j + 1 + 1) with hy
  have hy0 : 0 < y := by positivity
  set Λ := 1 + Real.log (P ^ (j + 1 + 1)) with hΛ
  have hΛeq : Λ = 1 + (j + 2) * L := by
    rw [hΛ, Real.log_pow, hL]; push_cast; ring
  have hΛ0 : 0 < Λ := by rw [hΛeq]; positivity
  set Z := y ^ (-(1 / 4 : ℝ)) * (P ^ (2 * (j + 1))) ^ (1 / 4 : ℝ) / (4 * Real.pi * Λ) with hZ
  -- the expression is `c₀ * Z ^ n`
  have hexpr : (48 * (C * y ^ (2 * n))) ^ (-(1 / 8 : ℝ)) / (2 * (98 + A)) *
      (P ^ (2 * n * (j + 1))) ^ (1 / 4 : ℝ) / ((2 * Real.pi) ^ n * (2 * Λ) ^ n) = c₀ * Z ^ n := by
    have e1 : (y ^ (2 * n)) ^ (-(1 / 8 : ℝ)) = (y ^ (-(1 / 4 : ℝ))) ^ n := by
      rw [← Real.rpow_natCast y, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast (y ^ _),
        ← Real.rpow_mul hy0.le]
      congr 1
      push_cast
      ring
    have e2 : (P ^ (2 * n * (j + 1))) ^ (1 / 4 : ℝ) = ((P ^ (2 * (j + 1))) ^ (1 / 4 : ℝ)) ^ n := by
      rw [show 2 * n * (j + 1) = 2 * (j + 1) * n by ring, pow_mul, rpow_pow_eq (by positivity)]
    rw [show 48 * (C * y ^ (2 * n)) = (48 * C) * y ^ (2 * n) by ring,
      Real.mul_rpow (by linarith) (by positivity), e1, e2, hZ, hc₀, div_pow, mul_pow (y ^ _),
      show 4 * Real.pi * Λ = 2 * Real.pi * (2 * Λ) by ring, mul_pow (2 * Real.pi)]
    ring
  -- `Z ≥ 2`
  have hZ2 : 2 ≤ Z := by
    have hpow : y ^ (-(1 / 4 : ℝ)) * (P ^ (2 * (j + 1))) ^ (1 / 4 : ℝ) =
        (28 : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ j := by
      rw [hy, Real.mul_rpow (by norm_num) (by positivity), hr, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le,
        ← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le, mul_assoc, ← Real.rpow_add hP0]
      congr 2
      push_cast
      ring
    have h28 : (28 : ℝ) ^ (-(1 / 4 : ℝ)) * (28 : ℝ) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hle := hj₀ j hj
    rw [hZ, hpow, le_div_iff₀ (by positivity)]
    rw [← hΛeq] at hle
    have h28pos : 0 < (28 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    calc 2 * (4 * Real.pi * Λ) = (28 : ℝ) ^ (-(1 / 4 : ℝ)) * (D * Λ) := by
          rw [hD, show (28 : ℝ) ^ (-(1 / 4 : ℝ)) * (8 * Real.pi * (28 : ℝ) ^ (1 / 4 : ℝ) * Λ) =
            8 * Real.pi * Λ * ((28 : ℝ) ^ (-(1 / 4 : ℝ)) * (28 : ℝ) ^ (1 / 4 : ℝ)) by ring, h28]
          ring
      _ ≤ (28 : ℝ) ^ (-(1 / 4 : ℝ)) * r ^ j := by gcongr
  have hpow2 : (2 : ℝ) ^ n ≤ Z ^ n := pow_le_pow_left₀ (by norm_num) hZ2 n
  have h2n : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    have : j + 1 < 2 ^ n := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) hn)
    exact_mod_cast this.le
  rw [hexpr]
  rw [div_lt_iff₀ hc₀0] at hBk
  nlinarith


section ClassNumber

variable (p k K)
variable [IsCMField K]

local notation3 "K⁺" => maximalRealSubfield K

omit [IsCMField K] in
include hp in
/-- The discriminant of the `p ^ (k + 1)`-th cyclotomic field is at least `p ^ (φ(p ^ (k + 1)) k)`
in absolute value. -/
lemma pow_le_natAbs_discr :
    p ^ ((p ^ (k + 1)).totient * k) ≤ (discr K).natAbs := by
  rw [IsCyclotomicExtension.Rat.discr_prime_pow p (k + 1) K, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine Nat.pow_le_pow_right hp.out.pos ?_
  rw [Nat.totient_prime_pow hp.out k.succ_pos, Nat.succ_sub_one, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have := hp.out.two_le
  have : (p - 1) * (k + 1) = (p - 1) * k + (p - 1) := by ring
  omega

omit [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] in
/-- A CM field has as many complex places as the degree of its maximal real subfield. -/
lemma nrComplexPlaces_eq_finrank_maximalRealSubfield :
    nrComplexPlaces K = Module.finrank ℚ K⁺ := by
  have h1 := card_add_two_mul_card_eq_rank K
  have h2 := finrank_eq_two_mul_finrank_maximalRealSubfield K
  rw [IsTotallyComplex.nrRealPlaces_eq_zero, zero_add] at h1
  omega

include hp in
/-- **Lower bound for the class number** of the `p ^ (k + 1)`-th cyclotomic field. -/
theorem classNumber_ge (hk : 2 ≤ k) :
    dedekindZeta_residue K * ((p : ℝ) ^ ((p ^ (k + 1)).totient * k)) ^ (1 / 4 : ℝ) /
      ((2 * Real.pi) ^ Module.finrank ℚ K⁺ *
        (2 * (1 + Real.log (p ^ (k + 1) : ℕ))) ^ Module.finrank ℚ K⁺) ≤ classNumber K := by
  refine le_trans ?_ (div_le_classNumber K)
  rw [nrComplexPlaces_eq_finrank_maximalRealSubfield K]
  set n := Module.finrank ℚ K⁺
  set κ := dedekindZeta_residue K
  set κ' := dedekindZeta_residue K⁺
  set B' := (2 * (1 + Real.log (p ^ (k + 1) : ℕ))) ^ n
  have hκ' : κ' ≤ B' := residue_maximalRealSubfield_le p k K hk
  have hκ'0 : 0 < κ' := dedekindZeta_residue_pos K⁺
  have hκ0 : 0 < κ := dedekindZeta_residue_pos K
  set d := |(discr K : ℝ)|
  set d' := |(discr K⁺ : ℝ)|
  have hd' : d' ^ 2 ≤ d := by
    have := natAbs_discr_maximalRealSubfield_sq_le K
    have h : ((discr K⁺).natAbs : ℝ) ^ 2 ≤ ((discr K).natAbs : ℝ) := by exact_mod_cast this
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  have hd'0 : 0 < d' := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K⁺))
  have hd0 : 0 < d := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hpd : (p : ℝ) ^ ((p ^ (k + 1)).totient * k) ≤ d := by
    have h : ((p ^ ((p ^ (k + 1)).totient * k) : ℕ) : ℝ) ≤ ((discr K).natAbs : ℝ) := by
      exact_mod_cast pow_le_natAbs_discr p k K
    simpa only [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] using h
  set e := d ^ (1 / 4 : ℝ)
  have he0 : 0 < e := Real.rpow_pos_of_pos hd0 _
  have hsd : Real.sqrt d = e * e := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd0]; norm_num
  have hsd' : Real.sqrt d' ≤ e := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, Real.rpow_mul hd'0.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd') (by norm_num)
  have hpe : ((p : ℝ) ^ ((p ^ (k + 1)).totient * k)) ^ (1 / 4 : ℝ) ≤ e :=
    Real.rpow_le_rpow (by positivity) hpd (by norm_num)
  have hpi : 0 < (2 * Real.pi) ^ n := by positivity
  have hsd'0 : 0 < Real.sqrt d' := Real.sqrt_pos.mpr hd'0
  rw [hsd, div_le_div_iff₀ (by positivity) (by positivity)]
  calc κ * ((p : ℝ) ^ ((p ^ (k + 1)).totient * k)) ^ (1 / 4 : ℝ) *
        ((2 * Real.pi) ^ n * κ' * Real.sqrt d')
      ≤ κ * e * ((2 * Real.pi) ^ n * B' * e) := by gcongr
    _ = κ * (e * e) * ((2 * Real.pi) ^ n * B') := by ring

end ClassNumber

end SectionConjecture.Standard.CyclotomicClassNumber
