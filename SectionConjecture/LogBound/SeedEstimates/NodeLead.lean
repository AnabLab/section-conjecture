import SectionConjecture.LogBound.SeedEstimates.NodeFrame

/-!
# The saturated frame from order tests

Addendum, Prop. "The moving system" (M3), `prop:disks` (D5) and `rem:beyond`. The hypotheses of
`saturate` (dominating graded minors, the full minor of order `a`, independent projected
vectors) follow from finitely many order tests at the centre: the Taylor coefficients of the
step minors below a fixed order vanish, and the leading ones are bounded below on the good locus.
Dividing by `s ^ a` and Cauchy's estimate on a fixed smaller disc give one shrink, uniform in the
point, on which the leading terms dominate.

## Main results

* `saturate_of_orders`: `saturate` from the order tests, with explicit value at the centre: the
  saturated frame at `s = 0` is the fixed vectors projected by the ratios of leading coefficients
  (`stepProj0`).
* `exists_div_pow`: dividing by `s ^ k` on the disc, with the bound of the maximum modulus
  principle on the half disc.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
open Filter Topology Metric

variable {α : Type} {m n : ℕ}

/-- The minor of the step `p` of `f Φ` on the rows `τ`. -/
def stepMinor (f : Matrix (Fin n) (Fin m) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (e : Fin n → ℤ) (σ : Fin n → Fin m) (p : ℤ) (τ : StepIx e p → Fin n) (y : α) (s : ℂ) : ℂ :=
  ((stepBlock f Φ e σ p y s).submatrix τ id).det

/-- The `k`-th Taylor coefficient at `0`. -/
def coeffAt (g : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k g 0 / k.factorial

/-- The value at the centre of the projection of the step `p`, read off the leading
coefficients: `Q_p(y, 0) i l` is the order-`a p` coefficient of the minor with row `l`
replaced by `i`, divided by that of the selected minor (Cramer). In de Rham frames these are
algebraic. -/
def stepProj0 (f : Matrix (Fin n) (Fin m) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (e : Fin n → ℤ) (σ : Fin n → Fin m) (ρ : ∀ p, StepIx e p → Fin n) (a : ℤ → ℕ) (p : ℤ)
    (y : α) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i (l : StepIx e p) =>
      coeffAt (stepMinor f Φ e σ p (Function.update (ρ p) l i) y) (a p) /
        coeffAt (stepMinor f Φ e σ p (ρ p) y) (a p)) * rowSel (ρ p)

/-- Dividing a holomorphic function on the disc by `s ^ k`, where its Taylor coefficients below
`k` vanish: the quotient is holomorphic on the disc, its value at `0` is the `k`-th Taylor
coefficient, and on the half disc it is bounded by the maximum modulus principle. -/
theorem exists_div_pow {g : ℂ → ℂ} {r M : ℝ} (k : ℕ) (hr : 0 < r)
    (hd : ∀ s : ℂ, ‖s‖ < r → DifferentiableAt ℂ g s) (hb : ∀ s : ℂ, ‖s‖ < r → ‖g s‖ ≤ M)
    (hord : ∀ j < k, iteratedDeriv j g 0 = 0) :
    ∃ h : ℂ → ℂ, (∀ s, g s = s ^ k * h s) ∧ (∀ s : ℂ, ‖s‖ < r → DifferentiableAt ℂ h s) ∧
      h 0 = coeffAt g k ∧ ∀ s : ℂ, ‖s‖ ≤ r / 2 → ‖h s‖ ≤ M * (2 / r) ^ k := by
  have han : AnalyticAt ℂ g 0 :=
    DifferentiableOn.analyticAt (fun t ht => (hd t (by simpa using ht)).differentiableWithinAt)
      (ball_mem_nhds 0 hr)
  obtain ⟨G, hGa, hG⟩ := han.exists_eq_sum_add_pow_mul (k + 1)
  have hsum : ∀ z : ℂ, ∑ i ∈ Finset.range (k + 1), (z ^ i / (i.factorial : ℂ)) •
      iteratedDeriv i g 0 = z ^ k * coeffAt g k := by
    intro z
    have h0 : ∑ i ∈ Finset.range k, (z ^ i / (i.factorial : ℂ)) • iteratedDeriv i g 0 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hord i (Finset.mem_range.mp hi), smul_zero]
    rw [Finset.sum_range_succ, h0, zero_add, coeffAt, smul_eq_mul]
    ring
  have heq : ∀ s, g s = s ^ k * (coeffAt g k + s * G s) := by
    intro s
    rw [hG s, hsum, smul_eq_mul]
    ring
  have hdiff : ∀ s : ℂ, ‖s‖ < r → DifferentiableAt ℂ (fun z => coeffAt g k + z * G z) s := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      exact (differentiableAt_const _).add (differentiableAt_id.mul hGa.differentiableAt)
    · have hev : (fun z => g z / z ^ k) =ᶠ[𝓝 s] fun z => coeffAt g k + z * G z := by
        filter_upwards [isOpen_compl_singleton.mem_nhds h0] with z hz
        rw [heq z, mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]
      exact ((hd s hs).div (differentiableAt_pow k) (pow_ne_zero _ h0)).congr_of_eventuallyEq
        hev.symm
  refine ⟨fun z => coeffAt g k + z * G z, heq, hdiff, by simp, fun s hs => ?_⟩
  have hr2 : r / 2 ≠ 0 := by positivity
  have hDC : DiffContOnCl ℂ (fun z => coeffAt g k + z * G z) (ball (0 : ℂ) (r / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hr2]
    intro z hz
    exact (hdiff z (by have := mem_closedBall_zero_iff.mp hz; linarith)).differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hDC (fun z hz => ?_)
    (by rw [closure_ball _ hr2]; exact mem_closedBall_zero_iff.mpr hs)
  rw [frontier_ball _ hr2, mem_sphere_zero_iff_norm] at hz
  have hgz := hb z (by linarith)
  rw [heq z, norm_mul, norm_pow, hz] at hgz
  show ‖coeffAt g k + z * G z‖ ≤ _
  calc ‖coeffAt g k + z * G z‖ = (r / 2) ^ k * ‖coeffAt g k + z * G z‖ * (2 / r) ^ k := by
        rw [mul_comm ((r / 2) ^ k), mul_assoc, ← mul_pow,
          show r / 2 * (2 / r) = 1 by field_simp, one_pow, mul_one]
    _ ≤ M * (2 / r) ^ k := mul_le_mul_of_nonneg_right hgz (by positivity)

/-- The determinant of a square block with at most `n` rows and entries bounded by `B ≥ 1`. -/
theorem norm_det_le_of_card {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {B : ℝ}
    (hB : 1 ≤ B) (h : ∀ i j, ‖A i j‖ ≤ B) {n : ℕ} (hn : Fintype.card ι ≤ n) :
    ‖A.det‖ ≤ (n.factorial : ℝ) * B ^ n := by
  have := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) h
  calc ‖A.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * B ^ Fintype.card ι := by
        simpa [nsmul_eq_mul] using this
    _ ≤ (n.factorial : ℝ) * B ^ n :=
        mul_le_mul (by exact_mod_cast Nat.factorial_le hn) (pow_le_pow_right₀ hB hn)
          (by positivity) (by positivity)

/-- A function with a Lipschitz bound at `0` stays at least half its value at `0` nearby. -/
theorem half_lower {h : ℂ → ℂ} {c L ρ : ℝ} (hL : 0 < L) (h0 : c ≤ ‖h 0‖)
    (hlip : ∀ s : ℂ, ‖s‖ < ρ → ‖h s - h 0‖ ≤ L * ‖s‖) (s : ℂ) (hs : ‖s‖ < min ρ (c / 2 / L)) :
    c / 2 ≤ ‖h s‖ := by
  have h1 := hlip s (lt_of_lt_of_le hs (min_le_left _ _))
  have h2 : L * ‖s‖ ≤ c / 2 := by
    have := lt_of_lt_of_le hs (min_le_right _ _)
    rw [lt_div_iff₀ hL, mul_comm] at this
    linarith
  have h3 : ‖h 0‖ - ‖h s‖ ≤ ‖h s - h 0‖ := by
    have := norm_sub_norm_le (h 0) (h s)
    rwa [norm_sub_rev] at this
  linarith

/-- Selecting rows after multiplying by `R_p`. -/
theorem mulVec_mul_rowSel {e : Fin n → ℤ} {p : ℤ} (X : Matrix (Fin n) (StepIx e p) ℂ)
    (ρ : StepIx e p → Fin n) (x : Fin n → ℂ) :
    Matrix.mulVec (X * rowSel ρ) x = Matrix.mulVec X (fun l => x (ρ l)) := by
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext l
  simp [rowSel, Matrix.mulVec, dotProduct]

/-- **The saturated frame from order tests** (N2; addendum (M3), `prop:disks` (D5),
`rem:beyond`). On the good locus the lower Taylor coefficients of the step minors vanish
identically, the selected leading coefficients and the leading coefficient of the full minor are
bounded below on `W`, and the fixed vectors are independent after projection at the centre.
Then one shrink gives the hypotheses of `saturate` with constants depending only on
`r, C, F, A, b, c, c_v, v, m, n`, and the saturated frame at the centre is explicit. -/
theorem saturate_of_orders (W : Set α) (d : Fin m → ℤ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    {r C F : ℝ} (hr : 0 < r) (hΦ : FrameFamilyBounds W d Φ r C)
    (f : α → Matrix (Fin n) (Fin m) ℂ) (hf : ∀ y ∈ W, ∀ i j, ‖f y i j‖ ≤ F)
    (e : Fin n → ℤ) (σ : Fin n → Fin m) (hσ : ∀ j, d (σ j) = e j)
    (ρ : ∀ p, StepIx e p → Fin n) (v : Fin n → Fin n → ℂ)
    (a : ℤ → ℕ) {A : ℕ} (ha : ∀ p, a p ≤ A) (b : ℕ) {c cv : ℝ} (hc : 0 < c) (hcv : 0 < cv)
    (rank : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → ∀ p,
      (fullBlock (f y) Φ d p y s).rank ≤ Fintype.card (StepIx e p))
    (order : ∀ y ∈ W, ∀ p (τ : StepIx e p → Fin n), ∀ k < a p,
      iteratedDeriv k (stepMinor (f y) Φ e σ p τ y) 0 = 0)
    (lead : ∀ y ∈ W, ∀ p, c ≤ ‖coeffAt (stepMinor (f y) Φ e σ p (ρ p) y) (a p)‖)
    (fullOrder : ∀ y ∈ W, ∀ k < b,
      iteratedDeriv k (fun s => ((f y * Φ y s).submatrix id σ).det) 0 = 0)
    (fullLead : ∀ y ∈ W, c ≤ ‖coeffAt (fun s => ((f y * Φ y s).submatrix id σ).det) b‖)
    (lower : ∀ y ∈ W, cv ≤ ‖(Matrix.of fun i j =>
      Matrix.mulVec (stepProj0 (f y) Φ e σ ρ a (e j) y) (v j) i).det‖) :
    ∃ r' C' c₁ : ℝ, 0 < r' ∧ r' ≤ r ∧ 0 < C' ∧ 0 < c₁ ∧
      ∃ Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ, FrameFamilyBounds W e Ψ r' C' ∧
      (∀ y ∈ W, ∀ i j, Ψ y 0 i j = Matrix.mulVec (stepProj0 (f y) Φ e σ ρ a (e j) y) (v j) i) ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' → ∀ i j,
        Ψ y s i j = Matrix.mulVec (stepProj (f y) Φ e σ ρ (e j) y s) (v j) i) ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        Shows (push (f y) (push (Φ y s) (std d))) e (Ψ y s)) ∧
      (∀ y ∈ W, ∀ p (x : Fin n → ℂ), x ∈ push (Ψ y 0) (std e) p ↔
        ∃ w : ℂ → Fin n → ℂ, AnalyticAt ℂ w 0 ∧
          (∀ᶠ s in 𝓝[≠] 0, w s ∈ push (f y) (push (Φ y s) (std d)) p) ∧ w 0 = x) ∧
      ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        c₁ * ‖s‖ ^ b ≤ ‖(((Ψ y s)⁻¹ * f y * Φ y s).submatrix id σ).det‖ := by
  -- the uniform constants
  set E1 : ℝ := max 1 (m * (max F 1 * max C 1)) with hE1def
  have hE1 : 1 ≤ E1 := le_max_left _ _
  set M0 : ℝ := (n.factorial : ℝ) * E1 ^ n with hM0def
  have hM0 : 0 < M0 := by positivity
  set q : ℝ := max 1 (2 / r) with hqdef
  have hq : 1 ≤ q := le_max_left _ _
  set M1 : ℝ := M0 * q ^ max A b with hM1def
  have hM1 : 0 < M1 := by positivity
  set L : ℝ := M1 / (r / 4) with hLdef
  have hL : 0 < L := by positivity
  have hc2 : 0 < c / 2 := by positivity
  set r₂ : ℝ := min (r / 4) (c / 2 / L) with hr₂def
  have hr₂ : 0 < r₂ := lt_min (by positivity) (by positivity)
  have hr₂r : r₂ ≤ r / 4 := min_le_left _ _
  set V : ℝ := ∑ j, ∑ k, ‖v j k‖ with hVdef
  have hv : ∀ j k, ‖v j k‖ ≤ V := fun j k =>
    (Finset.single_le_sum (f := fun k => ‖v j k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, ‖v j k‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set QB : ℝ := n * (M1 / (c / 2) * V) with hQBdef
  set DQ : ℝ := (n.factorial : ℝ) * max QB 1 ^ n with hDQdef
  have hDQ : 0 < DQ := by positivity
  set LQ : ℝ := DQ / (r₂ / 2) with hLQdef
  have hLQ : 0 < LQ := by positivity
  set r₃ : ℝ := min (r₂ / 2) (cv / 2 / LQ) with hr₃def
  have hr₃ : 0 < r₃ := lt_min (by positivity) (by positivity)
  have hr₃r₂ : r₃ ≤ r₂ / 2 := min_le_left _ _
  have hr₃r : r₃ ≤ r := by linarith
  have hpow : ∀ k : ℕ, k ≤ max A b → (2 / r) ^ k ≤ q ^ max A b := fun k hk =>
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans (pow_le_pow_right₀ hq hk)
  -- entries of `f Φ`
  have hent : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → ∀ i j, ‖(f y * Φ y s) i j‖ ≤ E1 := by
    intro y hy s hs i j
    refine (norm_mul_apply_le (f y) (Φ y s) (a := max F 1) (b := max C 1)
      (fun i k => (hf y hy i k).trans (le_max_left _ _))
      (fun k l => ((hΦ y hy s hs).2.2.1 k l).trans (le_max_left _ _)) i j).trans ?_
    simp only [Fintype.card_fin]
    exact le_max_right _ _
  have hdent : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → ∀ i j,
      DifferentiableAt ℂ (fun t => (f y * Φ y t) i j) s :=
    fun y hy s hs i j => differentiableAt_mul_entry (f y) (hΦ y hy s hs).1 i j
  -- the minors divided by their orders
  have hmin : ∀ y ∈ W, ∀ p (τ : StepIx e p → Fin n), ∃ h : ℂ → ℂ,
      (∀ s, stepMinor (f y) Φ e σ p τ y s = s ^ a p * h s) ∧
      (∀ s : ℂ, ‖s‖ < r → DifferentiableAt ℂ h s) ∧
      h 0 = coeffAt (stepMinor (f y) Φ e σ p τ y) (a p) ∧
      ∀ s : ℂ, ‖s‖ ≤ r / 2 → ‖h s‖ ≤ M1 := by
    intro y hy p τ
    obtain ⟨h, h1, h2, h3, h4⟩ := exists_div_pow (g := stepMinor (f y) Φ e σ p τ y) (M := M0)
      (a p) hr
      (fun s hs => differentiableAt_det
        (A := fun t => (stepBlock (f y) Φ e σ p y t).submatrix τ id)
        fun a' b' => hdent y hy s hs (τ a') (σ b'.1))
      (fun s hs => norm_det_le_of_card (A := (stepBlock (f y) Φ e σ p y s).submatrix τ id) hE1
        (fun a' b' => hent y hy s hs (τ a') (σ b'.1))
        ((Fintype.card_subtype_le _).trans (Fintype.card_fin n).le))
      (order y hy p τ)
    exact ⟨h, h1, h2, h3, fun s hs => (h4 s hs).trans
      (mul_le_mul_of_nonneg_left (hpow (a p) ((ha p).trans (le_max_left _ _))) hM0.le)⟩
  have hfull : ∀ y ∈ W, ∃ h : ℂ → ℂ,
      (∀ s, ((f y * Φ y s).submatrix id σ).det = s ^ b * h s) ∧
      (∀ s : ℂ, ‖s‖ < r → DifferentiableAt ℂ h s) ∧
      h 0 = coeffAt (fun s => ((f y * Φ y s).submatrix id σ).det) b ∧
      ∀ s : ℂ, ‖s‖ ≤ r / 2 → ‖h s‖ ≤ M1 := by
    intro y hy
    obtain ⟨h, h1, h2, h3, h4⟩ := exists_div_pow
      (g := fun s => ((f y * Φ y s).submatrix id σ).det) (M := M0) b hr
      (fun s hs => differentiableAt_det (A := fun t => (f y * Φ y t).submatrix id σ)
        fun a' b' => hdent y hy s hs a' (σ b'))
      (fun s hs => norm_det_le fun a' b' => hent y hy s hs a' (σ b'))
      (fullOrder y hy)
    exact ⟨h, h1, h2, h3, fun s hs => (h4 s hs).trans
      (mul_le_mul_of_nonneg_left (hpow b (le_max_right _ _)) hM0.le)⟩
  choose! hm hm_eq hm_diff hm_zero hm_bd using hmin
  choose! hF hF_eq hF_diff hF_zero hF_bd using hfull
  -- Cauchy on the quarter disc, and the leading coefficients persist
  have hlip : ∀ {h : ℂ → ℂ}, (∀ s : ℂ, ‖s‖ < r → DifferentiableAt ℂ h s) →
      (∀ s : ℂ, ‖s‖ ≤ r / 2 → ‖h s‖ ≤ M1) → ∀ s : ℂ, ‖s‖ < r / 4 → ‖h s - h 0‖ ≤ L * ‖s‖ := by
    intro h hd hb s hs
    have := (cauchy_half (r := r / 2) (B := M1) (by positivity)
      (fun t ht => hd t (by linarith)) (fun t ht => hb t ht.le)).2 s (by linarith)
    rwa [show r / 2 / 2 = r / 4 by ring] at this
  have hρlow : ∀ y ∈ W, ∀ p, ∀ s : ℂ, ‖s‖ < r₂ → c / 2 ≤ ‖hm y p (ρ p) s‖ := by
    intro y hy p s hs
    refine half_lower hL ?_ (hlip (hm_diff y hy p (ρ p)) (hm_bd y hy p (ρ p))) s hs
    rw [hm_zero y hy p (ρ p)]
    exact lead y hy p
  have hρne : ∀ y ∈ W, ∀ p, ∀ s : ℂ, ‖s‖ < r₂ → hm y p (ρ p) s ≠ 0 := by
    intro y hy p s hs h0
    have := hρlow y hy p s hs
    rw [h0, norm_zero] at this
    linarith
  have hFlow : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r₂ → c / 2 ≤ ‖hF y s‖ := by
    intro y hy s hs
    refine half_lower hL ?_ (hlip (hF_diff y hy) (hF_bd y hy)) s hs
    rw [hF_zero y hy]
    exact fullLead y hy
  -- the hypotheses of `saturate` on the shrunken disc
  have hminor : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r₃ → ∀ p,
      ((stepBlock (f y) Φ e σ p y s).submatrix (ρ p) id).det ≠ 0 ∧
      ∀ τ : StepIx e p → Fin n, ‖((stepBlock (f y) Φ e σ p y s).submatrix τ id).det‖ ≤
        M1 / (c / 2) * ‖((stepBlock (f y) Φ e σ p y s).submatrix (ρ p) id).det‖ := by
    intro y hy s hs hsr p
    have hs2 : ‖s‖ < r₂ := by linarith
    have hlo := hρlow y hy p s hs2
    have e1 : ((stepBlock (f y) Φ e σ p y s).submatrix (ρ p) id).det =
        s ^ a p * hm y p (ρ p) s := hm_eq y hy p (ρ p) s
    refine ⟨by rw [e1]; exact mul_ne_zero (pow_ne_zero _ hs) (hρne y hy p s hs2), fun τ => ?_⟩
    have e2 : ((stepBlock (f y) Φ e σ p y s).submatrix τ id).det = s ^ a p * hm y p τ s :=
      hm_eq y hy p τ s
    have hb := hm_bd y hy p τ s (by linarith)
    have hK : ‖hm y p τ s‖ ≤ M1 / (c / 2) * ‖hm y p (ρ p) s‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
      exact mul_le_mul hb hlo hc2.le hM1.le
    rw [e1, e2, norm_mul, norm_mul, norm_pow]
    calc ‖s‖ ^ a p * ‖hm y p τ s‖ ≤ ‖s‖ ^ a p * (M1 / (c / 2) * ‖hm y p (ρ p) s‖) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = M1 / (c / 2) * (‖s‖ ^ a p * ‖hm y p (ρ p) s‖) := by ring
  have hfull' : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r₃ →
      c / 2 * ‖s‖ ^ b ≤ ‖((f y * Φ y s).submatrix id σ).det‖ := by
    intro y hy s _ hsr
    rw [hF_eq y hy s, norm_mul, norm_pow, mul_comm (c / 2)]
    exact mul_le_mul_of_nonneg_left (hFlow y hy s (by linarith)) (by positivity)
  -- the projected vectors, continued over the centre
  obtain ⟨Qf, hQf⟩ : ∃ Qf : α → ℂ → Matrix (Fin n) (Fin n) ℂ, ∀ y s i j, Qf y s i j =
      ∑ l : StepIx e (e j), hm y (e j) (Function.update (ρ (e j)) l i) s /
        hm y (e j) (ρ (e j)) s * v j (ρ (e j) l) := ⟨_, fun _ _ _ _ => rfl⟩
  have hQ1 : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r₂ → ∀ i j,
      Qf y s i j = Matrix.mulVec (stepProj (f y) Φ e σ ρ (e j) y s) (v j) i := by
    intro y hy s hs hsr i j
    have hρ0 := hρne y hy (e j) s hsr
    rw [hQf, stepProj_mulVec]
    simp only [Matrix.mulVec, dotProduct, mul_inv_rows_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e1 := hm_eq y hy (e j) (ρ (e j)) s
    have e2 := hm_eq y hy (e j) (Function.update (ρ (e j)) l i) s
    simp only [stepMinor] at e1 e2
    rw [e1, e2]
    field_simp
  have hQ0 : ∀ y ∈ W, ∀ i j,
      Qf y 0 i j = Matrix.mulVec (stepProj0 (f y) Φ e σ ρ a (e j) y) (v j) i := by
    intro y hy i j
    rw [hQf, stepProj0, mulVec_mul_rowSel]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hm_zero y hy, hm_zero y hy]
  have hQd : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r₂ → ∀ i j,
      DifferentiableAt ℂ (fun t => Qf y t i j) s := by
    intro y hy s hs i j
    have hsr : ‖s‖ < r := by linarith
    simp only [hQf]
    exact DifferentiableAt.fun_sum fun l _ =>
      ((hm_diff y hy _ _ s hsr).div (hm_diff y hy _ _ s hsr) (hρne y hy (e j) s hs)).mul_const _
  have hQb : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r₂ → ∀ i j, ‖Qf y s i j‖ ≤ QB := by
    intro y hy s hs i j
    have hlo := hρlow y hy (e j) s hs
    rw [hQf]
    calc ‖∑ l : StepIx e (e j), hm y (e j) (Function.update (ρ (e j)) l i) s /
          hm y (e j) (ρ (e j)) s * v j (ρ (e j) l)‖
        ≤ ∑ _l : StepIx e (e j), M1 / (c / 2) * V := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul, norm_div]
          exact mul_le_mul (div_le_div₀ hM1.le (hm_bd y hy _ _ s (by linarith)) hc2 hlo)
            (hv _ _) (norm_nonneg _) (by positivity)
      _ = Fintype.card (StepIx e (e j)) * (M1 / (c / 2) * V) := by simp
      _ ≤ QB := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le)
          (by positivity)
  have hdetQ : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r₃ → cv / 2 ≤ ‖(Qf y s).det‖ := by
    intro y hy
    have hd : ∀ s : ℂ, ‖s‖ < r₂ → DifferentiableAt ℂ (fun t => (Qf y t).det) s :=
      fun s hs => differentiableAt_det (hQd y hy s hs)
    have hb : ∀ s : ℂ, ‖s‖ < r₂ → ‖(Qf y s).det‖ ≤ DQ :=
      fun s hs => norm_det_le fun i j => (hQb y hy s hs i j).trans (le_max_left _ _)
    have h0 : cv ≤ ‖(Qf y 0).det‖ := by
      have : Qf y 0 = Matrix.of fun i j =>
          Matrix.mulVec (stepProj0 (f y) Φ e σ ρ a (e j) y) (v j) i := by
        ext i j
        exact hQ0 y hy i j
      rw [this]
      exact lower y hy
    exact half_lower (h := fun t => (Qf y t).det) hLQ h0 (cauchy_half hr₂ hd hb).2
  -- apply `saturate` on the shrunken disc, and identify the frame at the centre
  obtain ⟨r', C', c₁, hr', hr'r, hC', hc₁, Ψ, hΨ, hΨeq, hsh, hsat, hgm⟩ :=
    saturate W d Φ hr₃ (fun y hy s hs => hΦ y hy s (lt_of_lt_of_le hs hr₃r)) f e σ hσ ρ v
      (K := M1 / (c / 2)) (a := b) hc2 (by positivity : 0 < cv / 2)
      (fun y hy s hs hsr p => rank y hy s hs (lt_of_lt_of_le hsr hr₃r) p)
      hminor hfull'
      (fun y hy s hs hsr => by
        have hQ : Qf y s = Matrix.of fun i j =>
            Matrix.mulVec (stepProj (f y) Φ e σ ρ (e j) y s) (v j) i := by
          ext i j
          exact hQ1 y hy s hs (by linarith) i j
        rw [← hQ]
        exact hdetQ y hy s hsr)
  refine ⟨r', C', c₁, hr', hr'r.trans hr₃r, hC', hc₁, Ψ, hΨ, ?_, hΨeq, hsh, hsat, hgm⟩
  intro y hy i j
  rw [← hQ0 y hy i j]
  have hr'0 : ‖(0 : ℂ)‖ < r' := by rw [norm_zero]; exact hr'
  have hr₂0 : ‖(0 : ℂ)‖ < r₂ := by rw [norm_zero]; exact hr₂
  refine sub_eq_zero.mp (eq_zero_of_punctured (g := fun t => Ψ y t i j - Qf y t i j)
    (((hΨ y hy 0 hr'0).1 i j).sub (hQd y hy 0 hr₂0 i j)).continuousAt ?_)
  have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball (0 : ℂ) r' :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr')
  filter_upwards [hball, self_mem_nhdsWithin] with t ht hne
  have hne' : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
  have htr : ‖t‖ < r' := by simpa using ht
  rw [hΨeq y hy t hne' htr i j, hQ1 y hy t hne' (by linarith) i j, sub_self]

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
