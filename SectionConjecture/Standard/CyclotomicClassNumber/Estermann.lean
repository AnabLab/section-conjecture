/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-!
# Estermann's lemma (the analytic core of the Brauer–Siegel argument)

Let `Z(s) = ∑ aₙ n^{-s}` be a Dirichlet series with `aₙ ≥ 0`, `a₁ = 1`, which continues to a
neighbourhood of the disc `|s - 2| ≤ 3/2` apart from a simple pole at `s = 1` with residue
`κ > 0`. Write `G(s) = Z(s) - κ / (s - 1)` and expand at `s = 2`: the Taylor coefficients of `Z`
are `(-1)ᵏ bₖ` with `bₖ = ∑ aₙ (log n)ᵏ n^{-2} / k! ≥ 0` and `b₀ ≥ 1`, so those of `G` are
`(-1)ᵏ (bₖ - κ)`. If `Z(σ) ≤ 0` for some real `σ ∈ [3/4, 1)`, Cauchy's estimate on the circle
`|s - 2| = 3/2` gives a lower bound for `κ` in terms of `1 - σ` and of a bound `M` for `|G|` on
that circle. This is the argument of T. Estermann, *On Dirichlet's L functions*, J. London
Math. Soc. 23 (1948), and of C. L. Siegel's proof of the Brauer–Siegel theorem; see also
S. Lang, *Algebraic Number Theory*, Chapter XVI, §2 (the lemma before Theorem 1).

The statement is phrased abstractly: the function `G`, its Taylor coefficients at `2`, and the
sign condition at `σ` are hypotheses.
-/

open Complex Metric Filter

namespace SectionConjecture.Standard.CyclotomicClassNumber

/-- **Estermann's lemma.** Let `G` be holomorphic on `|s - 2| < 2` and bounded by `M ≥ 1` on the
circle `|s - 2| = 3/2`. Assume that its Taylor coefficients at `2` are
`G⁽ᵏ⁾(2) / k! = (-1)ᵏ (bₖ - κ)` with `bₖ ≥ 0`, `b₀ ≥ 1`, and that
`Re G(σ) - κ / (1 - σ) ≤ 0` for some `σ ∈ [3/4, 1)`. Then for every `K` with
`12 M (5/6)ᴷ ≤ 1` we have `κ (K (2 - σ)ᴷ + 1 / (1 - σ)) ≥ 1/2`. -/
theorem estermann {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 2 2)) {M : ℝ} (hM1 : 1 ≤ M)
    (hM : ∀ s ∈ sphere (2 : ℂ) (3 / 2), ‖G s‖ ≤ M) {κ : ℝ} {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hb0 : 1 ≤ b 0)
    (hcoef : ∀ k, iteratedDeriv k G 2 = (k.factorial : ℂ) * (-1) ^ k * ((b k - κ : ℝ) : ℂ))
    {σ : ℝ} (hσ1 : 3 / 4 ≤ σ) (hσ2 : σ < 1) (hzero : (G σ).re ≤ κ / (1 - σ))
    {K : ℕ} (hK : 12 * M * (5 / 6 : ℝ) ^ K ≤ 1) :
    1 / 2 ≤ κ * (K * (2 - σ) ^ K + 1 / (1 - σ)) := by
  set x : ℝ := 2 - σ with hx
  have hx1 : 1 < x := by linarith
  have hx2 : x ≤ 5 / 4 := by linarith
  have hδ : 0 < 1 - σ := by linarith
  -- Taylor expansion at `2`.
  have hmem : (σ : ℂ) ∈ ball (2 : ℂ) 2 := by
    rw [mem_ball, dist_eq, ← ofReal_ofNat, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  have hsum := hasSum_taylorSeries_on_ball hG hmem
  have hterm : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹ • ((σ : ℂ) - 2) ^ k • iteratedDeriv k G 2) =
      (((b k - κ) * x ^ k : ℝ) : ℂ) := by
    intro k
    rw [hcoef, smul_eq_mul, smul_eq_mul]
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have : ((σ : ℂ) - 2) ^ k * (-1) ^ k = (x : ℂ) ^ k := by
      rw [← mul_pow, hx]; push_cast; ring_nf
    push_cast
    field_simp
    rw [← this]; ring
  simp_rw [hterm] at hsum
  have hre : HasSum (fun k => (b k - κ) * x ^ k) (G σ).re := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re hsum
  -- Cauchy estimates.
  have hdc : DiffContOnCl ℂ G (ball (2 : ℂ) (3 / 2)) :=
    hG.diffContOnCl_ball (closedBall_subset_ball (by norm_num))
  have hcauchy : ∀ k, |b k - κ| ≤ M / (3 / 2) ^ k := by
    intro k
    have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num) hdc hM
    rw [hcoef, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Complex.norm_natCast, norm_real, Real.norm_eq_abs] at h
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [mul_div_assoc] at h
    exact le_of_mul_le_mul_left h hf
  -- the tail
  set ρ : ℝ := x / (3 / 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 5 / 6 := by rw [hρ, div_le_iff₀ (by norm_num)]; linarith
  have htail_bd : ∀ k, |(b (k + K) - κ) * x ^ (k + K)| ≤ M * ρ ^ K * ρ ^ k := by
    intro k
    rw [abs_mul, abs_of_pos (by positivity : 0 < x ^ (k + K))]
    calc |b (k + K) - κ| * x ^ (k + K) ≤ M / (3 / 2) ^ (k + K) * x ^ (k + K) :=
          mul_le_mul_of_nonneg_right (hcauchy _) (by positivity)
      _ = M * ρ ^ K * ρ ^ k := by
          rw [hρ, mul_assoc, ← pow_add, add_comm K k, div_pow, div_mul_eq_mul_div,
            mul_div_assoc, div_pow x, div_pow (3 : ℝ) 2]
  have hgeo : Summable (fun k => M * ρ ^ K * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 (by linarith)).mul_left _
  have htail_sum : Summable (fun k => (b (k + K) - κ) * x ^ (k + K)) :=
    Summable.of_norm_bounded hgeo (fun k => by rw [Real.norm_eq_abs]; exact htail_bd k)
  have hsplit := (hre.summable.sum_add_tsum_nat_add K)
  rw [hre.tsum_eq] at hsplit
  have htail_ge : -(1 / 2) ≤ ∑' k, (b (k + K) - κ) * x ^ (k + K) := by
    have h1 : -(∑' k, M * ρ ^ K * ρ ^ k) ≤ ∑' k, (b (k + K) - κ) * x ^ (k + K) := by
      rw [← tsum_neg]
      exact Summable.tsum_le_tsum (fun k => neg_le_of_abs_le (htail_bd k)) hgeo.neg htail_sum
    have h2 : ∑' k, M * ρ ^ K * ρ ^ k ≤ 1 / 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 (by linarith)]
      have h3 : (1 - ρ)⁻¹ ≤ 6 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h4 : ρ ^ K ≤ (5 / 6) ^ K := pow_le_pow_left₀ hρ0 hρ1 K
      have h5 : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith)
      calc M * ρ ^ K * (1 - ρ)⁻¹ ≤ M * (5 / 6) ^ K * 6 := by gcongr
        _ ≤ 1 / 2 := by linarith
    linarith
  -- the head
  have hhead : 1 - κ * (K * x ^ K) ≤ ∑ k ∈ Finset.range K, (b k - κ) * x ^ k ∨ κ < 0 := by
    rcases lt_or_ge κ 0 with hκ | hκ
    · exact Or.inr hκ
    left
    have hK1 : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h] at hK; norm_num at hK; linarith
      · exact h
    have hb_sum : 1 ≤ ∑ k ∈ Finset.range K, b k * x ^ k := by
      calc (1 : ℝ) ≤ b 0 * x ^ 0 := by simpa using hb0
        _ ≤ ∑ k ∈ Finset.range K, b k * x ^ k :=
          Finset.single_le_sum (f := fun k => b k * x ^ k)
            (fun k _ => mul_nonneg (hb k) (by positivity)) (Finset.mem_range.mpr hK1)
    have hx_sum : ∑ k ∈ Finset.range K, x ^ k ≤ K * x ^ K := by
      calc ∑ k ∈ Finset.range K, x ^ k ≤ ∑ _k ∈ Finset.range K, x ^ K :=
            Finset.sum_le_sum (fun k hk => pow_le_pow_right₀ hx1.le
              (Finset.mem_range.mp hk).le)
        _ = K * x ^ K := by simp
    have : ∑ k ∈ Finset.range K, (b k - κ) * x ^ k =
        ∑ k ∈ Finset.range K, b k * x ^ k - κ * ∑ k ∈ Finset.range K, x ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hx_sum hκ]
  rcases hhead with hhead | hκ
  · have : 1 / 2 ≤ κ * (K * x ^ K) + κ / (1 - σ) := by linarith
    rw [mul_add, mul_one_div]; linarith
  · -- if `κ < 0`, the hypothesis `hzero` and the tail estimate are contradictory
    exfalso
    have hhd : 0 ≤ ∑ k ∈ Finset.range K, (b k - κ) * x ^ k :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (by linarith [hb k]) (by positivity))
    have hK1 : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h] at hK; norm_num at hK; linarith
      · exact h
    have hb1 : b 0 - κ ≤ ∑ k ∈ Finset.range K, (b k - κ) * x ^ k := by
      have := Finset.single_le_sum (f := fun k => (b k - κ) * x ^ k)
        (fun k _ => mul_nonneg (by linarith [hb k]) (by positivity)) (Finset.mem_range.mpr hK1)
      simpa using this
    have : κ / (1 - σ) < 0 := div_neg_of_neg_of_pos hκ hδ
    linarith

end SectionConjecture.Standard.CyclotomicClassNumber
