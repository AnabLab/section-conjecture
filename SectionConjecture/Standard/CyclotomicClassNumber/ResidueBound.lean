/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.Standard.CyclotomicClassNumber.Estermann
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# A lower bound for the residue of a Dedekind-type zeta function

Let `Φ(s) = (s - 1) L(f, s)` for an L-series `L(f, s)` with nonnegative coefficients and
`f 1 ≥ 1`, and suppose that `Φ` extends holomorphically to the disc `|s - 2| < 2` with
`Φ(1) = κ`. Estermann's argument (`estermann`) bounds `κ` from below in terms of a bound for `Φ`
on the circle `|s - 2| = 3/2` and a point `σ ∈ [3/4, 1)` with `Re Φ(σ) ≥ 0`
(`le_residue_mul`). We also show that such a `Φ` is real on the real segment `(0, 4)`
(`im_eq_zero_of_mem_Ioo`).
-/

open Complex Metric Filter Topology

namespace SectionConjecture.Standard.CyclotomicClassNumber

variable {f : ℕ → ℝ} {Φ : ℂ → ℂ} {κ : ℝ}

/-- Iterating `LSeries.logMul` multiplies by a power of the logarithm. -/
lemma iterate_logMul (k : ℕ) (g : ℕ → ℂ) (n : ℕ) :
    (LSeries.logMul^[k] g) n = (Real.log n : ℂ) ^ k * g n := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, LSeries.logMul, pow_succ,
      Complex.ofReal_log n.cast_nonneg, Complex.ofReal_natCast]
    ring

/-- The value at `2` of the L-series of `logᵏ · f`, for real `f`. -/
lemma LSeries_logMul_two (k : ℕ) :
    LSeries (LSeries.logMul^[k] fun n => (f n : ℂ)) 2 =
      ((∑' n : ℕ, f n * Real.log n ^ k / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, iterate_logMul]
    push_cast
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    ring

/-- The iterated derivatives of `s ↦ (s - 1)⁻¹` at `2`. -/
lemma iteratedDeriv_inv_sub_one (k : ℕ) :
    iteratedDeriv k (fun s : ℂ => (s - 1)⁻¹) 2 = (-1) ^ k * k.factorial := by
  have := congrFun (iter_deriv_inv_linear_sub k (1 : ℂ) 1) 2
  simp only [one_mul, one_pow, mul_one] at this
  rw [iteratedDeriv_eq_iterate, this]
  norm_num


/-- The normalized Taylor coefficients at `2` of an L-series with coefficients `f`. -/
noncomputable def taylorCoeff (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑' n : ℕ, f n * Real.log n ^ k / (n : ℝ) ^ 2) / k.factorial

/-- The coefficients `taylorCoeff f k` are nonnegative when `f` is. -/
lemma taylorCoeff_nonneg (hf : ∀ n, 0 ≤ f n) (k : ℕ) : 0 ≤ taylorCoeff f k :=
  div_nonneg (tsum_nonneg fun n => div_nonneg (mul_nonneg (hf n)
    (pow_nonneg (Real.log_natCast_nonneg n) _)) (by positivity)) (by positivity)

/-- The coefficient `taylorCoeff f 0 = ∑ f n / n²` is at least `f 1`. -/
lemma one_le_taylorCoeff_zero (hf : ∀ n, 0 ≤ f n) (hf1 : 1 ≤ f 1)
    (hsum : LSeriesSummable (fun n => (f n : ℂ)) 2) : 1 ≤ taylorCoeff f 0 := by
  have hs : Summable fun n : ℕ => f n / (n : ℝ) ^ 2 := by
    refine (hsum.norm).congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (hf n)]
      norm_num
  simp only [taylorCoeff, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  calc (1 : ℝ) ≤ f 1 / ((1 : ℕ) : ℝ) ^ 2 := by simpa using hf1
    _ ≤ _ := hs.le_tsum 1 fun n _ => div_nonneg (hf n) (by positivity)

/-- The iterated derivatives at `2` of `(Φ(s) - κ) / (s - 1)`, where `Φ(s) = (s - 1) L(f, s)`. -/
lemma iteratedDeriv_dslope
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s)
    (hΦeq : ∀ s : ℂ, 1 < s.re → Φ s = (s - 1) * LSeries (fun n => (f n : ℂ)) s)
    (hκ : Φ 1 = κ) (k : ℕ) :
    iteratedDeriv k (dslope Φ 1) 2 =
      (k.factorial : ℂ) * (-1) ^ k * ((taylorCoeff f k - κ : ℝ) : ℂ) := by
  set L := LSeries (fun n => (f n : ℂ))
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : dslope Φ 1 =ᶠ[𝓝 2] fun s => L s - κ * (s - 1)⁻¹ := by
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [dslope_of_ne _ hs1, slope_def_field, hΦeq s hs, hκ]
    field_simp
  have habs : LSeries.abscissaOfAbsConv (fun n => (f n : ℂ)) < (2 : ℂ).re := by
    refine (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (x := 1) fun y hy => hsum y (by simpa using hy)).trans_lt ?_
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hL : ContDiffAt ℂ k L 2 := by
    have hd : DifferentiableOn ℂ L {s : ℂ | 1 < s.re} := fun s hs =>
      (LSeries_hasDerivAt
        ((LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
          (x := 1) fun y hy => hsum y (by simpa using hy)).trans_lt
          (by exact_mod_cast hs))).differentiableAt.differentiableWithinAt
    exact (hd.contDiffOn hopen).contDiffAt (hopen.mem_nhds (by norm_num))
  have hI : ContDiffAt ℂ k (fun s : ℂ => κ * (s - 1)⁻¹) 2 := by
    refine contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv ?_)
    norm_num
  rw [hev.iteratedDeriv_eq, show (fun s => L s - κ * (s - 1)⁻¹) =
      L - fun s : ℂ => (κ : ℂ) * (s - 1)⁻¹ from rfl, iteratedDeriv_sub hL hI,
    iteratedDeriv_const_mul _ ((contDiffAt_id.sub contDiffAt_const).inv (by norm_num)),
    iteratedDeriv_inv_sub_one, LSeries_iteratedDeriv k habs, LSeries_logMul_two, taylorCoeff]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast
  field_simp


/-- **Brauer–Siegel–Estermann lower bound for the residue.** -/
theorem le_residue_mul (hf : ∀ n, 0 ≤ f n) (hf1 : 1 ≤ f 1)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s)
    (hΦ : DifferentiableOn ℂ Φ (ball 2 2))
    (hΦeq : ∀ s : ℂ, 1 < s.re → Φ s = (s - 1) * LSeries (fun n => (f n : ℂ)) s)
    (hκ : Φ 1 = κ) {M : ℝ} (hM1 : 1 ≤ M) (hκM : |κ| ≤ M)
    (hM : ∀ s ∈ sphere (2 : ℂ) (3 / 2), ‖Φ s‖ ≤ M)
    {σ : ℝ} (hσ1 : 3 / 4 ≤ σ) (hσ2 : σ < 1) (hre : 0 ≤ (Φ σ).re)
    {K : ℕ} (hK : 48 * M * (5 / 6 : ℝ) ^ K ≤ 1) :
    1 / 2 ≤ κ * (K * (2 - σ) ^ K + 1 / (1 - σ)) := by
  have h1 : (1 : ℂ) ∈ ball (2 : ℂ) 2 := by rw [mem_ball, dist_eq]; norm_num
  have hG : DifferentiableOn ℂ (dslope Φ 1) (ball 2 2) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h1)).mpr hΦ
  refine estermann hG (M := 4 * M) (by linarith) (fun s hs => ?_) (taylorCoeff_nonneg hf)
    (one_le_taylorCoeff_zero hf hf1 (hsum 2 (by norm_num)))
    (iteratedDeriv_dslope hsum hΦeq hκ) hσ1 hσ2 ?_ (by linarith)
  · have hs1 : s ≠ 1 := by
      rintro rfl; rw [mem_sphere, dist_eq] at hs; norm_num at hs
    have hd : 1 / 2 ≤ ‖s - 1‖ := by
      rw [mem_sphere, dist_eq] at hs
      have := norm_sub_norm_le (s - 2) (s - 1)
      rw [hs, show s - 2 - (s - 1) = -1 by ring, norm_neg, norm_one] at this
      linarith
    rw [dslope_of_ne _ hs1, slope_def_field, hκ, norm_div]
    rw [div_le_iff₀ (by linarith)]
    calc ‖Φ s - κ‖ ≤ ‖Φ s‖ + ‖(κ : ℂ)‖ := norm_sub_le _ _
      _ ≤ M + M := by
        gcongr
        · exact hM s hs
        · rwa [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 4 * M * ‖s - 1‖ := by nlinarith
  · have hσ1' : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ2.ne
    rw [dslope_of_ne _ hσ1', slope_def_field, hκ, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    have hδ : 0 < 1 - σ := by linarith
    rw [show σ - 1 = -(1 - σ) by ring, div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith) hδ.le


/-- A function as in `le_residue_mul` is real on the real segment `(0, 4)`. -/
theorem im_eq_zero_of_mem_Ioo
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s)
    (hΦ : DifferentiableOn ℂ Φ (ball 2 2))
    (hΦeq : ∀ s : ℂ, 1 < s.re → Φ s = (s - 1) * LSeries (fun n => (f n : ℂ)) s)
    (hκ : Φ 1 = κ) {σ : ℝ} (hσ0 : 0 < σ) (hσ4 : σ < 4) : (Φ σ).im = 0 := by
  rcases eq_or_ne σ 1 with rfl | hσ1
  · rw [Complex.ofReal_one, hκ, Complex.ofReal_im]
  have h1 : (1 : ℂ) ∈ ball (2 : ℂ) 2 := by rw [mem_ball, dist_eq]; norm_num
  have hG : DifferentiableOn ℂ (dslope Φ 1) (ball 2 2) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h1)).mpr hΦ
  have hmem : (σ : ℂ) ∈ ball (2 : ℂ) 2 := by
    rw [mem_ball, dist_eq, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hG hmem
  have hGim : (dslope Φ 1 σ).im = 0 := by
    have := (Complex.hasSum_im hT)
    have hz : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹ • ((σ : ℂ) - 2) ^ n •
        iteratedDeriv n (dslope Φ 1) 2).im = 0 := by
      intro n
      rw [iteratedDeriv_dslope hsum hΦeq hκ n, smul_eq_mul, smul_eq_mul,
        show ((n.factorial : ℂ))⁻¹ * (((σ : ℂ) - 2) ^ n * ((n.factorial : ℂ) * (-1) ^ n *
          ((taylorCoeff f n - κ : ℝ) : ℂ))) = (((n.factorial : ℝ)⁻¹ * ((σ - 2) ^ n *
          ((n.factorial : ℝ) * (-1) ^ n * (taylorCoeff f n - κ))) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_im _
    simp only [hz] at this
    exact this.unique hasSum_zero
  have hσ1' : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1
  have : Φ σ = κ + ((σ : ℂ) - 1) * dslope Φ 1 σ := by
    rw [dslope_of_ne _ hσ1', slope_def_field, hκ]
    field_simp [sub_ne_zero.mpr hσ1']
    ring
  rw [this, Complex.add_im, Complex.ofReal_im, Complex.mul_im, hGim, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.ofReal_im]
  ring

end SectionConjecture.Standard.CyclotomicClassNumber
