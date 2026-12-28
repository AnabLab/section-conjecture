import SectionConjecture.LogBound.PlaneAnchor.RootBound

/-!
# Growth of the comb mesh and branch discriminant

This file proves step C2.9 of the plane anchor plan on issue #2721 (issue #3419).
Coefficient bounds control the roots, the inverse ordered difference product controls the
inverse mesh, and factorization over the listed roots controls the reciprocal discriminant.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.AlgebraicGeometry.ZilberPink.Coefficients

namespace DiscriminantGrowth

/-- A pointwise norm bound transfers polynomial growth. -/
private theorem bound_of_norm_le {T E F : Type} [Norm E] [Norm F] {g : Growth T}
    {f : T → E} {h : T → F} (hh : g.Bound h) (hle : ∀ t, ‖f t‖ ≤ ‖h t‖) :
    g.Bound f := by
  obtain ⟨k, hk⟩ := hh
  exact ⟨k, fun t ↦ (hle t).trans (hk t)⟩

/-- Negating a function preserves polynomial growth. -/
private theorem neg_bound {T E : Type} [SeminormedAddCommGroup E] {g : Growth T}
    {f : T → E} (hf : g.Bound f) : g.Bound (fun t ↦ -f t) :=
  bound_of_norm_le hf fun t ↦ (norm_neg (f t)).le

/-- Finitely many polynomial bounds admit one exponent, including for an empty family. -/
private theorem uniform_bound {T I E : Type} [Fintype I] [Norm E] (g : Growth T)
    (f : I → T → E) (hf : ∀ i, g.Bound (f i)) :
    ∃ k : ℕ, ∀ t i, ‖f i t‖ ≤ g.base t ^ k := by
  classical
  choose k hk using hf
  exact ⟨Finset.univ.sup k, fun t i ↦ (hk i t).trans
    (pow_le_pow_right₀ (g.one t) (Finset.le_sup (Finset.mem_univ i)))⟩

/-- A degree-sized list of distinct roots gives the evaluation factorization. -/
private theorem eval_eq_prod {n : ℕ} (P : Polynomial ℂ) (z : Fin n → ℂ)
    (hd : P.natDegree = n) (hz : ∀ i, P.IsRoot (z i)) (hinj : Function.Injective z)
    (x : ℂ) : P.eval x = P.leadingCoeff * ∏ i, (x - z i) := by
  have hdvd : (∏ i, (Polynomial.X - Polynomial.C (z i))) ∣ P :=
    Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hinj)
      fun i ↦ (Polynomial.dvd_iff_isRoot).mpr (hz i)
  have heq := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_X_sub_C z Finset.univ) hdvd (by simp [hd])
  conv_lhs => rw [heq]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]

end DiscriminantGrowth

/-- The inverse mesh and the reciprocal discriminant at an arbitrary point
on any leg admit global power bounds. z lists the unrotated roots. -/
theorem discriminant_growth {T : Type} (g : Growth T) {n : ℕ}
    (P : T → Polynomial ℂ) (z : T → Fin n → ℂ)
    (hd : ∀ t, (P t).natDegree = n) (hl : ∀ t, (P t).leadingCoeff ≠ 0)
    (hc : ∀ i ≤ n, g.Bound (fun t => (P t).coeff i))
    (hi : g.Bound (fun t => (P t).leadingCoeff⁻¹))
    (hz : ∀ t i, (P t).IsRoot (z t i)) (inj : ∀ t, Function.Injective (z t))
    (hdiff : g.Bound (fun t =>
      (∏ ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2}, (z t ij.val.1 - z t ij.val.2))⁻¹))
    {c : ℝ} (hpos : 0 < c) (R r : T → ℝ)
    (hR : ∀ t, R t = 1 ∨ ∃ i, R t = ‖z t i‖)
    (hr : ∀ t, r t = 1 ∨ ∃ i j, i ≠ j ∧ c * ‖z t i - z t j‖ ≤ 4 * r t)
    (x : T → ℂ)
    (hx : ∀ t, ‖x t‖ ≤ 2 * (R t + 2))
    (dist : ∀ t i, r t ≤ ‖x t - z t i‖) :
    g.Bound R ∧ g.Bound (fun t => (r t)⁻¹) ∧ g.Bound x ∧
      (∀ t, (P t).eval (x t) ≠ 0) ∧ g.Bound (fun t => ((P t).eval (x t))⁻¹) := by
  classical
  have hb : ∀ i, g.Bound (fun t ↦ z t i) :=
    fun i ↦ root_bound g n P hd hl hc hi (fun t ↦ z t i) (fun t ↦ hz t i)
  obtain ⟨e, he⟩ := DiscriminantGrowth.uniform_bound g (fun i t ↦ z t i) hb
  have hRb : g.Bound R := by
    refine ⟨e, fun t ↦ ?_⟩
    rcases hR t with h | ⟨i, h⟩
    · simpa [h] using one_le_pow₀ (g.one t) (n := e)
    · simpa only [h, norm_norm] using he t i
  have hdb : ∀ ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2},
      g.Bound (fun t ↦ z t ij.val.1 - z t ij.val.2) := by
    intro ij
    simpa only [sub_eq_add_neg] using
      (hb ij.val.1).add (DiscriminantGrowth.neg_bound (hb ij.val.2))
  obtain ⟨d, hdif⟩ := inverse_factors g
    (fun (ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2}) t ↦ z t ij.val.1 - z t ij.val.2)
    hdb (fun t ↦ Finset.prod_ne_zero_iff.mpr fun ij _ ↦
      sub_ne_zero.mpr ((inj t).ne ij.property)) hdiff
  have hrp : ∀ t, 0 < r t := by
    intro t
    rcases hr t with h | ⟨i, j, hij, h⟩
    · rw [h]; norm_num
    · have hp := mul_pos hpos (norm_pos_iff.mpr (sub_ne_zero.mpr ((inj t).ne hij)))
      linarith
  have hrb : g.Bound (fun t ↦ (r t)⁻¹) := by
    have hpow : g.Bound (fun t ↦ g.base t ^ d) :=
      ⟨d, fun t ↦ (Real.norm_of_nonneg (pow_nonneg (g.nonneg t) d)).le⟩
    apply DiscriminantGrowth.bound_of_norm_le
      ((Growth.const (g := g) (1 : ℝ)).add ((Growth.const (4 / c)).mul hpow))
    intro t
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hrp t).le)]
    apply le_trans _ (Real.le_norm_self _)
    rcases hr t with h | ⟨i, j, hij, h⟩
    · rw [h, inv_one]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg (g.nonneg t) d))
    · have hp : 0 < ‖z t i - z t j‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr ((inj t).ne hij))
      have hlow : (c / 4) * ‖z t i - z t j‖ ≤ r t := by linarith
      have hinv : (r t)⁻¹ ≤ (4 / c) * ‖z t i - z t j‖⁻¹ := by
        calc
          _ ≤ ((c / 4) * ‖z t i - z t j‖)⁻¹ := inv_anti₀ (by positivity) hlow
          _ = _ := by rw [mul_inv, inv_div]
      have hbound : ‖z t i - z t j‖⁻¹ ≤ g.base t ^ d := by
        simpa only [norm_inv] using hdif t ⟨(i, j), hij⟩
      exact hinv.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans
        (le_add_of_nonneg_left zero_le_one))
  have hxb : g.Bound x := by
    apply DiscriminantGrowth.bound_of_norm_le
      ((Growth.const (g := g) (2 : ℝ)).mul (hRb.add (Growth.const (2 : ℝ))))
    exact fun t ↦ (hx t).trans (Real.le_norm_self _)
  have hfac : ∀ t, (P t).eval (x t) = (P t).leadingCoeff * ∏ i, (x t - z t i) :=
    fun t ↦ DiscriminantGrowth.eval_eq_prod (P t) (z t) (hd t) (hz t) (inj t) (x t)
  have hne : ∀ t i, x t - z t i ≠ 0 :=
    fun t i ↦ norm_pos_iff.mp ((hrp t).trans_le (dist t i))
  refine ⟨hRb, hrb, hxb, ?_, ?_⟩
  · intro t
    rw [hfac t]
    exact mul_ne_zero (hl t) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne t i)
  · have hfib : ∀ i, g.Bound (fun t ↦ (x t - z t i)⁻¹) := by
      intro i
      apply DiscriminantGrowth.bound_of_norm_le hrb
      intro t
      simp only [norm_inv]
      rw [Real.norm_of_nonneg (hrp t).le]
      exact inv_anti₀ (hrp t) (dist t i)
    exact (hi.mul (Growth.prod (s := Finset.univ) (fun i _ ↦ hfib i))).congr
      fun t ↦ by simp only [hfac t, mul_inv, Finset.prod_inv_distrib]

end SectionConjecture.LogBound.PlaneAnchor.Comb
