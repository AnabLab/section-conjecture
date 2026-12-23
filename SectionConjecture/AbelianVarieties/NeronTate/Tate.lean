import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tate's limit, abstractly

Let `G` be an abelian group and `h : G → ℝ` with
* `h̃ = h + h ∘ neg` satisfying the parallelogram law up to `C`, and
* `|h(2x) - 3 h(x) - h(-x)| ≤ C`.
Then `h(2ⁿ x)/4ⁿ → q(x)` for every `x`, `q` satisfies the parallelogram law exactly, and
`|2 q - h̃| ≤ C'`. Writing `a = h + h∘neg` and `b = h - h∘neg`, we have
`a(2x) = 4a(x) + O(1)` and `b(2x) = 2b(x) + O(1)`, so `a(2ⁿx)/4ⁿ` converges geometrically
and `b(2ⁿx)/4ⁿ → 0`. Hindry–Silverman, *Diophantine Geometry*, Thm B.4.1.
-/

open Filter Topology

namespace SectionConjecture.AV

namespace TateLimit

variable {G : Type} [AddCommGroup G]

lemma two_pow_succ_nsmul (n : ℕ) (x : G) :
    (2 ^ (n + 1) : ℕ) • x = 2 • ((2 ^ n : ℕ) • x) := by
  rw [pow_succ, mul_comm, ← smul_smul]

/-- A sequence with `|f (n + 1) - 2 f n| ≤ K` grows at most like `2ⁿ`. -/
lemma abs_le_of_double {f : ℕ → ℝ} {K : ℝ}
    (hf : ∀ n, |f (n + 1) - 2 * f n| ≤ K) (n : ℕ) :
    |f n| ≤ 2 ^ n * (|f 0| + K) - K := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hf n
    have h2 : |f (n + 1)| ≤ 2 * |f n| + K := by
      have := abs_sub_abs_le_abs_sub (f (n + 1)) (2 * f n)
      rw [abs_mul, abs_two] at this
      linarith
    rw [pow_succ]
    nlinarith

/-- A sequence with `|f (n + 1) - 4 f n| ≤ K` has `f n / 4ⁿ` converging to a limit
within `K / 3` of `f 0`. -/
lemma exists_tendsto_of_quadruple {f : ℕ → ℝ} {K : ℝ}
    (hf : ∀ n, |f (n + 1) - 4 * f n| ≤ K) :
    ∃ L, Tendsto (fun n => f n / 4 ^ n) atTop (𝓝 L) ∧ |f 0 - L| ≤ K / 3 := by
  have hu : ∀ n : ℕ, dist (f n / 4 ^ n) (f (n + 1) / 4 ^ (n + 1)) ≤ K / 4 * (1 / 4) ^ n := by
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    have h4 : (0 : ℝ) < 4 ^ (n + 1) := by positivity
    have : f (n + 1) / 4 ^ (n + 1) - f n / 4 ^ n = (f (n + 1) - 4 * f n) / 4 ^ (n + 1) := by
      rw [pow_succ]; field_simp
    rw [this, abs_div, abs_of_pos h4, div_le_iff₀ h4, one_div, inv_pow, pow_succ]
    have : K / 4 * (4 ^ n)⁻¹ * (4 ^ n * 4) = K := by field_simp
    rw [this]
    exact hf n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 4 : ℝ) (K / 4) (by norm_num) hu)
  refine ⟨L, hL, ?_⟩
  have := dist_le_of_le_geometric_of_tendsto₀ (1 / 4 : ℝ) (K / 4) (by norm_num) hu hL
  rw [Real.dist_eq] at this
  simp only [pow_zero, div_one] at this
  have e : K / 4 / (1 - 1 / 4) = K / 3 := by ring
  rw [e] at this
  exact this

end TateLimit

open TateLimit in
theorem tate_limit {G : Type} [AddCommGroup G] (h : G → ℝ) (C : ℝ)
    (hpar : ∀ x y, |(h (x + y) + h (-(x + y))) + (h (x - y) + h (-(x - y))) -
      2 * (h x + h (-x)) - 2 * (h y + h (-y))| ≤ C)
    (htwo : ∀ x, |h (2 • x) - 3 * h x - h (-x)| ≤ C) :
    ∃ q : G → ℝ, (∀ x, Tendsto (fun n : ℕ => h ((2 ^ n : ℕ) • x) / 4 ^ n) atTop (𝓝 (q x))) ∧
      (∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) ∧
      ∃ C' : ℝ, ∀ x, |2 * q x - h x - h (-x)| ≤ C' := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (htwo 0)
  set a : G → ℝ := fun x => h x + h (-x) with ha
  set b : G → ℝ := fun x => h x - h (-x) with hb
  have hpow (x : G) (n : ℕ) : -((2 ^ n : ℕ) • x) = (2 ^ n : ℕ) • (-x) := (smul_neg _ _).symm
  have h2a (x : G) : |a (2 • x) - 4 * a x| ≤ 2 * C := by
    have h1 := htwo x
    have h2 := htwo (-x)
    rw [smul_neg, neg_neg] at h2
    simp only [ha]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have h2b (x : G) : |b (2 • x) - 2 * b x| ≤ 2 * C := by
    have h1 := htwo x
    have h2 := htwo (-x)
    rw [smul_neg, neg_neg] at h2
    simp only [hb]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hlim (x : G) : ∃ L, Tendsto (fun n : ℕ => a ((2 ^ n : ℕ) • x) / 4 ^ n) atTop (𝓝 L) ∧
      |a x - L| ≤ 2 * C / 3 := by
    obtain ⟨L, hL, hL'⟩ := exists_tendsto_of_quadruple (f := fun n => a ((2 ^ n : ℕ) • x))
      (K := 2 * C) (fun n => by rw [two_pow_succ_nsmul]; exact h2a _)
    exact ⟨L, hL, by simpa using hL'⟩
  choose Q hQ hQ' using hlim
  have hb0 (x : G) : Tendsto (fun n : ℕ => b ((2 ^ n : ℕ) • x) / 4 ^ n) atTop (𝓝 0) := by
    have hbound := abs_le_of_double (f := fun n => b ((2 ^ n : ℕ) • x)) (K := 2 * C)
      (fun n => by rw [two_pow_succ_nsmul]; exact h2b _)
    have hg : Tendsto (fun n : ℕ => (|b x| + 2 * C) * (1 / 2) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (|b x| + 2 * C)
    refine squeeze_zero_norm (fun n => ?_) hg
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
      div_le_iff₀ (by positivity)]
    have h := hbound n
    simp only [pow_zero, one_smul] at h
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have hpos : (0 : ℝ) ≤ 2 ^ n := by positivity
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [h4]
    have : (|b x| + 2 * C) * (1 / 2) ^ n * (2 ^ n * 2 ^ n) = (|b x| + 2 * C) * 2 ^ n := by
      calc (|b x| + 2 * C) * (1 / 2) ^ n * (2 ^ n * 2 ^ n)
          = (|b x| + 2 * C) * ((1 / 2) ^ n * 2 ^ n) * 2 ^ n := by ring
        _ = (|b x| + 2 * C) * 2 ^ n := by rw [h2, mul_one]
    rw [this]
    nlinarith [abs_nonneg (b x)]
  refine ⟨fun x => Q x / 2, fun x => ?_, fun x y => ?_, 2 * C / 3, fun x => ?_⟩
  · have := ((hQ x).add (hb0 x)).div_const 2
    rw [add_zero] at this
    refine this.congr (fun n => ?_)
    simp only [ha, hb]
    ring
  · have hw : Tendsto (fun n : ℕ => (a ((2 ^ n : ℕ) • (x + y)) / 4 ^ n +
        a ((2 ^ n : ℕ) • (x - y)) / 4 ^ n) - 2 * (a ((2 ^ n : ℕ) • x) / 4 ^ n) -
        2 * (a ((2 ^ n : ℕ) • y) / 4 ^ n)) atTop
        (𝓝 (Q (x + y) + Q (x - y) - 2 * Q x - 2 * Q y)) :=
      (((hQ (x + y)).add (hQ (x - y))).sub ((hQ x).const_mul 2)).sub ((hQ y).const_mul 2)
    have hw0 : Tendsto (fun n : ℕ => (a ((2 ^ n : ℕ) • (x + y)) / 4 ^ n +
        a ((2 ^ n : ℕ) • (x - y)) / 4 ^ n) - 2 * (a ((2 ^ n : ℕ) • x) / 4 ^ n) -
        2 * (a ((2 ^ n : ℕ) • y) / 4 ^ n)) atTop (𝓝 0) := by
      have hg : Tendsto (fun n : ℕ => C * (1 / 4) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num)).const_mul C
      refine squeeze_zero_norm (fun n => ?_) hg
      have hp := hpar ((2 ^ n : ℕ) • x) ((2 ^ n : ℕ) • y)
      rw [← smul_add, ← smul_sub] at hp
      have h4 : (0 : ℝ) < 4 ^ n := by positivity
      have : (a ((2 ^ n : ℕ) • (x + y)) / 4 ^ n + a ((2 ^ n : ℕ) • (x - y)) / 4 ^ n) -
          2 * (a ((2 ^ n : ℕ) • x) / 4 ^ n) - 2 * (a ((2 ^ n : ℕ) • y) / 4 ^ n) =
          ((h ((2 ^ n : ℕ) • (x + y)) + h (-((2 ^ n : ℕ) • (x + y)))) +
            (h ((2 ^ n : ℕ) • (x - y)) + h (-((2 ^ n : ℕ) • (x - y)))) -
            2 * (h ((2 ^ n : ℕ) • x) + h (-((2 ^ n : ℕ) • x))) -
            2 * (h ((2 ^ n : ℕ) • y) + h (-((2 ^ n : ℕ) • y)))) / 4 ^ n := by
        simp only [ha]; ring
      have hC4 : C * (1 / 4) ^ n * 4 ^ n = C := by
        rw [mul_assoc, ← mul_pow]; norm_num
      rw [this, Real.norm_eq_abs, abs_div, abs_of_pos h4, div_le_iff₀ h4, hC4]
      exact hp
    have := tendsto_nhds_unique hw hw0
    linarith
  · have := hQ' x
    simp only [ha] at this
    rw [abs_sub_comm] at this
    have e : 2 * (Q x / 2) - h x - h (-x) = Q x - (h x + h (-x)) := by ring
    rw [e]
    exact this

end SectionConjecture.AV
