import SectionConjecture.Masser.S1.Schwarz
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# S1b. Schwarz lemma with small values (one variable)

If an entire function `F` is at most `ε` at the integers `0, …, N` and at most `M` on the
circle of radius `R ≥ 2r`, `r ≥ N`, then on the disc of radius `r`
`|F| ≤ M (4r/R)^(N+1) + 3 (N+1) ε (16 r)^N / N!`.

Proof: Lagrange interpolation `I` of `F` at `0, …, N`; apply `Masser.norm_le_of_zeros`
to `F - I`, bounding the Lagrange basis by `|ℓ_s(z)| ≤ 2^N (|z| + N)^N / N!`.
-/

open Finset

namespace SectionConjecture.Masser

/-! ### Schwarz lemma with small values -/

theorem norm_natCast_sub_natCast (a b : ℕ) : ‖(a : ℂ) - b‖ = |(a : ℝ) - b| := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

/-- `∏_{t ≤ N, t ≠ s} |s - t| = s! (N - s)!`. -/
theorem prod_norm_sub_eq (N s : ℕ) (hs : s ≤ N) :
    ∏ t ∈ (range (N + 1)).erase s, ‖(s : ℂ) - t‖ =
      ((s.factorial * (N - s).factorial : ℕ) : ℝ) := by
  have hsplit : (range (N + 1)).erase s = range s ∪ Ico (s + 1) (N + 1) := by
    ext t
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range s) (Ico (s + 1) (N + 1)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [mem_range, mem_Ico] at h1 h2
    omega
  rw [hsplit, prod_union hdisj, Nat.cast_mul]
  congr 1
  · have h1 : ∀ t ∈ range s, ‖(s : ℂ) - t‖ = (((s - 1 - t) + 1 : ℕ) : ℝ) := by
      intro t ht
      rw [mem_range] at ht
      rw [norm_natCast_sub_natCast, abs_of_nonneg (by
        have : (t : ℝ) ≤ s := by exact_mod_cast ht.le
        linarith)]
      rw [show s - 1 - t + 1 = s - t by omega, Nat.cast_sub ht.le]
    rw [prod_congr rfl h1, prod_range_reflect (fun j => ((j + 1 : ℕ) : ℝ)) s,
      ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  · rw [prod_Ico_eq_prod_range, show N + 1 - (s + 1) = N - s by omega]
    have h2 : ∀ k ∈ range (N - s), ‖(s : ℂ) - ((s + 1 + k : ℕ) : ℂ)‖ = ((k + 1 : ℕ) : ℝ) := by
      intro k _
      rw [norm_natCast_sub_natCast]
      push_cast
      rw [show (s : ℝ) - (s + 1 + k) = -(k + 1) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    rw [prod_congr rfl h2, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

/-- The Lagrange basis at `0, …, N` is bounded by `2^N (|w| + N)^N / N!`. -/
theorem norm_lagrange_le (N s : ℕ) (hs : s ≤ N) (w : ℂ) :
    ‖∏ t ∈ (range (N + 1)).erase s, (w - t) / ((s : ℂ) - t)‖ ≤
      2 ^ N * (‖w‖ + N) ^ N / N.factorial := by
  rw [norm_prod]
  simp_rw [norm_div]
  rw [prod_div_distrib, prod_norm_sub_eq N s hs]
  have hcard : #((range (N + 1)).erase s) = N := by
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hs)), card_range]
    rfl
  have hpt : ∀ t ∈ (range (N + 1)).erase s, ‖w - t‖ ≤ ‖w‖ + N := by
    intro t ht
    have ht' : t ≤ N := by
      have := (mem_erase.mp ht).2
      rw [mem_range] at this
      omega
    calc ‖w - t‖ ≤ ‖w‖ + ‖(t : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + N := by
        rw [Complex.norm_natCast]
        have : (t : ℝ) ≤ N := by exact_mod_cast ht'
        linarith
  have hnum : ∏ t ∈ (range (N + 1)).erase s, ‖w - t‖ ≤ (‖w‖ + N) ^ N :=
    calc ∏ t ∈ (range (N + 1)).erase s, ‖w - t‖
        ≤ ∏ _t ∈ (range (N + 1)).erase s, (‖w‖ + N) :=
          Finset.prod_le_prod₀ (fun t _ => norm_nonneg (w - (t : ℂ))) hpt
      _ = (‖w‖ + N) ^ N := by rw [prod_const, hcard]
  have hfac : (N.factorial : ℝ) ≤ 2 ^ N * ((s.factorial * (N - s).factorial : ℕ) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hs
    have hc := Nat.choose_le_two_pow N s
    have : N.factorial ≤ 2 ^ N * (s.factorial * (N - s).factorial) := by
      rw [← h, mul_assoc]
      exact Nat.mul_le_mul_right _ hc
    exact_mod_cast this
  have hpos : (0 : ℝ) < ((s.factorial * (N - s).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [div_le_div_iff₀ hpos (by exact_mod_cast Nat.factorial_pos N)]
  calc (∏ t ∈ (range (N + 1)).erase s, ‖w - t‖) * N.factorial
      ≤ (‖w‖ + N) ^ N * (2 ^ N * ((s.factorial * (N - s).factorial : ℕ) : ℝ)) :=
        mul_le_mul hnum hfac (by positivity) (by positivity)
    _ = 2 ^ N * (‖w‖ + N) ^ N * ((s.factorial * (N - s).factorial : ℕ) : ℝ) := by ring

/-- **Schwarz lemma with small values.** If `|F| ≤ ε` at `0, …, N` and `|F| ≤ M` on the
circle of radius `R ≥ 2r`, `r ≥ N`, then `|F| ≤ M (4r/R)^(N+1) + 3 (N+1) ε (16r)^N / N!`
on the disc of radius `r`. -/
theorem norm_le_of_small_values {N : ℕ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {ε M r R : ℝ} (hε : 0 ≤ ε) (hr : (N : ℝ) ≤ r) (hr0 : 0 < r) (hR : 2 * r ≤ R)
    (hsmall : ∀ s : ℕ, s ≤ N → ‖F s‖ ≤ ε) (hM : ∀ w, ‖w‖ = R → ‖F w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z‖ ≤ M * (4 * r / R) ^ (N + 1) + 3 * (N + 1) * ε * (16 * r) ^ N / N.factorial := by
  classical
  set S := range (N + 1) with hS
  let ℓ : ℕ → ℂ → ℂ := fun s w => ∏ t ∈ S.erase s, (w - t) / ((s : ℂ) - t)
  let I : ℂ → ℂ := fun w => ∑ s ∈ S, F s * ℓ s w
  have hR0 : 0 < R := by linarith
  have hrR : r < R := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM R (by simp [abs_of_pos hR0]))
  have hℓdiff : ∀ s, Differentiable ℂ (ℓ s) := fun s => by
    simp only [ℓ]
    fun_prop
  have hI : Differentiable ℂ I := by
    simp only [I]
    fun_prop
  have hℓval : ∀ s ∈ S, ∀ t ∈ S, ℓ s t = if t = s then 1 else 0 := by
    intro s hs t ht
    split_ifs with h
    · subst h
      refine prod_eq_one fun u hu => div_self (sub_ne_zero.mpr ?_)
      exact_mod_cast (Ne.symm (mem_erase.mp hu).1)
    · exact prod_eq_zero (mem_erase.mpr ⟨h, ht⟩) (by simp)
  have hIval : ∀ t ∈ S, I t = F t := by
    intro t ht
    simp only [I]
    rw [sum_congr rfl fun s hs => by rw [hℓval s hs t ht], ]
    simp only [mul_ite, mul_one, mul_zero]
    simp [sum_ite_eq, ht]
  let G : ℂ → ℂ := fun w => F w - I w
  have hG : Differentiable ℂ G := hF.sub hI
  have hℓb : ∀ s ∈ S, ∀ w, ‖ℓ s w‖ ≤ 2 ^ N * (‖w‖ + N) ^ N / N.factorial :=
    fun s hs w => norm_lagrange_le N s (Nat.lt_succ_iff.mp (mem_range.mp hs)) w
  have hIb : ∀ w, ‖I w‖ ≤ (N + 1) * ε * (2 ^ N * (‖w‖ + N) ^ N / N.factorial) := by
    intro w
    calc ‖I w‖ ≤ ∑ s ∈ S, ‖F s * ℓ s w‖ := norm_sum_le _ _
      _ ≤ ∑ _s ∈ S, ε * (2 ^ N * (‖w‖ + N) ^ N / N.factorial) := by
        refine sum_le_sum fun s hs => ?_
        rw [norm_mul]
        exact mul_le_mul (hsmall s (Nat.lt_succ_iff.mp (mem_range.mp hs))) (hℓb s hs w)
          (norm_nonneg _) hε
      _ = (N + 1) * ε * (2 ^ N * (‖w‖ + N) ^ N / N.factorial) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
  -- `G` vanishes at `0, …, N`.
  have hord : ∀ b, (count S (fun t : ℕ => (t : ℂ)) b : ℕ∞) ≤ analyticOrderAt G b := by
    intro b
    by_cases hb : ∃ t ∈ S, (t : ℂ) = b
    · obtain ⟨t, ht, rfl⟩ := hb
      have hc : count S (fun t : ℕ => (t : ℂ)) t ≤ 1 := by
        refine (card_le_card fun u hu => ?_).trans (card_singleton t).le
        simp only [mem_filter] at hu
        exact mem_singleton.mpr (by exact_mod_cast hu.2)
      refine (Nat.cast_le.mpr hc).trans ?_
      have h0 : G t = 0 := by simp only [G, hIval t ht, sub_self]
      have := ((hG.analyticAt (t : ℂ)).analyticOrderAt_ne_zero).mpr h0
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr this)
    · push Not at hb
      have : count S (fun t : ℕ => (t : ℂ)) b = 0 := by
        simp only [count, card_eq_zero, filter_eq_empty_iff]
        exact fun t ht => hb t ht
      simp [this]
  set A : ℝ := 2 ^ N * (R + N) ^ N / N.factorial
  have hGM : ∀ w, ‖w‖ = R → ‖G w‖ ≤ M + (N + 1) * ε * A := by
    intro w hw
    calc ‖G w‖ ≤ ‖F w‖ + ‖I w‖ := norm_sub_le _ _
      _ ≤ M + (N + 1) * ε * A := by
        have := hIb w
        rw [hw] at this
        exact add_le_add (hM w hw) this
  have hq : ∀ t ∈ S, ‖(t : ℂ)‖ ≤ r := fun t ht => by
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp ht))).trans hr
  have hGz := norm_le_of_zeros S (fun t : ℕ => (t : ℂ)) hG hord hr0.le hrR hq hGM hz
  rw [hS, card_range] at hGz
  -- Numerical part.
  set X := 2 * r / (R - r)
  set Y := 4 * r / R
  have hX0 : 0 ≤ X := div_nonneg (by linarith) (by linarith)
  have hXY : X ≤ Y := by
    rw [div_le_div_iff₀ (by linarith) hR0]
    nlinarith
  have hY2 : Y ≤ 2 := by
    rw [div_le_iff₀ hR0]
    linarith
  have hY0 : 0 ≤ Y := by positivity
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hAY : A * Y ^ (N + 1) ≤ 2 * (16 * r) ^ N / N.factorial := by
    have h16 : 2 * (R + N) * Y ≤ 16 * r := by
      simp only [Y]
      rw [mul_div_assoc', div_le_iff₀ hR0]
      nlinarith
    have : A * Y ^ (N + 1) = (2 * (R + N) * Y) ^ N * Y / N.factorial := by
      simp only [A]
      rw [pow_succ, mul_pow, mul_pow]
      field_simp
    rw [this, div_le_div_iff_of_pos_right hfac]
    calc (2 * (R + N) * Y) ^ N * Y ≤ (16 * r) ^ N * 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h16 N) hY2 hY0 (by positivity)
      _ = 2 * (16 * r) ^ N := by ring
  have hB : 2 ^ N * (‖z‖ + N) ^ N / N.factorial ≤ (16 * r) ^ N / N.factorial := by
    rw [div_le_div_iff_of_pos_right hfac, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg z]) N
  have hc : 0 ≤ (N + 1 : ℝ) * ε := by positivity
  calc ‖F z‖ = ‖G z + I z‖ := by simp only [G, sub_add_cancel]
    _ ≤ ‖G z‖ + ‖I z‖ := norm_add_le _ _
    _ ≤ (M + (N + 1) * ε * A) * X ^ (N + 1) +
        (N + 1) * ε * (2 ^ N * (‖z‖ + N) ^ N / N.factorial) := add_le_add hGz (hIb z)
    _ ≤ (M + (N + 1) * ε * A) * Y ^ (N + 1) +
        (N + 1) * ε * ((16 * r) ^ N / N.factorial) := by
      gcongr
    _ = M * Y ^ (N + 1) + (N + 1) * ε * (A * Y ^ (N + 1)) +
        (N + 1) * ε * ((16 * r) ^ N / N.factorial) := by ring
    _ ≤ M * Y ^ (N + 1) + (N + 1) * ε * (2 * (16 * r) ^ N / N.factorial) +
        (N + 1) * ε * ((16 * r) ^ N / N.factorial) := by gcongr
    _ = M * (4 * r / R) ^ (N + 1) + 3 * (N + 1) * ε * (16 * r) ^ N / N.factorial := by
      simp only [Y]
      ring

end SectionConjecture.Masser
