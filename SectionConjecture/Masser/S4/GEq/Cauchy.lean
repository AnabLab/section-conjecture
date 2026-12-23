import Oka.Analytic.ParametricCircleIntegral

/-!
# S4. Cauchy coefficients on a polydisc and a Schwarz lemma

For an entire function `F` on `ℂ^m` and `ρ > 0`, `cauchyCoeff ρ F d` is the `d`-th Cauchy
coefficient on the torus of radius `ρ`. By the Cauchy formula on the polydisc (`oka`),
`F(y) = ∑_d c_d y^d` for `‖y‖ < ρ`, and `‖c_d‖ ≤ M / ρ ^ |d|` if `‖F‖ ≤ M` on the torus.
Hence (Schwarz lemma) if `c_d = 0` whenever all `d i < T`, then `‖F(y)‖ ≤ 2 ^ m M / 2 ^ T`
for `‖y‖ ≤ ρ / 4`.
-/

open Complex MeasureTheory

namespace SectionConjecture.Masser

noncomputable section

namespace S4

variable {m : ℕ}

/-- The `d`-th Cauchy coefficient of `F` on the torus of radius `ρ` centred at `0`. -/
def cauchyCoeff (ρ : ℝ) (F : (Fin m → ℂ) → ℂ) (d : Fin m →₀ ℕ) : ℂ :=
  (2 * ↑Real.pi * Complex.I)⁻¹ ^ m •
    ∯ ζ in T((0 : Fin m → ℂ), fun _ ↦ ρ), (∏ i, (ζ i ^ (d i + 1))⁻¹) • F ζ

theorem norm_torusMap_apply {ρ : ℝ} (hρ : 0 < ρ) (θ : Fin m → ℝ) (i : Fin m) :
    ‖torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ i‖ = ρ := by
  simp [torusMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ]

theorem norm_torusMap {ρ : ℝ} (hρ : 0 < ρ) (θ : Fin m → ℝ) :
    ‖torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ‖ ≤ ρ :=
  (pi_norm_le_iff_of_nonneg hρ.le).mpr fun i => (norm_torusMap_apply hρ θ i).le

/-- Cauchy's expansion of an entire function on the polydisc of radius `ρ`. -/
theorem hasSum_cauchyCoeff {ρ : ℝ} (hρ : 0 < ρ) {F : (Fin m → ℂ) → ℂ}
    (hF : Differentiable ℂ F) {y : Fin m → ℂ} (hy : ∀ i, ‖y i‖ < ρ) :
    HasSum (fun d => cauchyCoeff ρ F d * ∏ i, y i ^ d i) (F y) := by
  have hnorm := norm_torusMap_apply (m := m) hρ
  have hne : ∀ (θ : Fin m → ℝ) (i), torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ i ≠ 0 := by
    intro θ i hz
    have h := hnorm θ i
    rw [hz, norm_zero] at h
    exact hρ.ne h
  have hpt : ∀ θ : Fin m → ℝ,
      HasSum (fun d : Fin m →₀ ℕ ↦
          ((∏ i, (torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ i ^ (d i + 1))⁻¹) *
              ∏ i, (y i) ^ (d i)) * F (torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ))
        ((∏ i, (torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ i - y i)⁻¹) *
            F (torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ)) := fun θ =>
    (hasSum_cauchyKernel (torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ) y
      (fun i => hne θ i) (fun i => by rw [hnorm]; exact hy i)).mul_right _
  have hB := hasSum_torusIntegral
    (F := fun d ζ => ((∏ i, (ζ i ^ (d i + 1))⁻¹) * ∏ i, (y i) ^ (d i)) * F ζ)
    (S := fun ζ => (∏ i, (ζ i - y i)⁻¹) * F ζ)
    (fun d => torusIntegrable_cauchyTerm hρ hF.continuous.continuousOn y d)
    (summable_integral_norm_cauchyTerm hρ hy) hpt
  have hw : ∀ i, y i ∈ Metric.ball (0 : ℂ) ρ := fun i => by
    rw [Metric.mem_ball, dist_zero_right]; exact hy i
  have hV : (2 * ↑Real.pi * Complex.I)⁻¹ ^ m •
      (∯ ζ in T((0 : Fin m → ℂ), fun _ ↦ ρ), (∏ i, (ζ i - y i)⁻¹) * F ζ) = F y := by
    rw [cauchy_torus_formula F 0 (fun _ ↦ ρ) (fun _ => hρ) hF.differentiableOn y hw]
    simp only [smul_eq_mul]
  rw [← hV]
  have hfun : (fun d : Fin m →₀ ℕ ↦ (2 * ↑Real.pi * Complex.I)⁻¹ ^ m •
      (∯ ζ in T((0 : Fin m → ℂ), fun _ ↦ ρ),
        ((∏ i, (ζ i ^ (d i + 1))⁻¹) * ∏ i, (y i) ^ (d i)) * F ζ)) =
      fun d => cauchyCoeff ρ F d * ∏ i, y i ^ d i := by
    funext d
    rw [cauchyCoeff, show (fun ζ : Fin m → ℂ =>
          ((∏ i, (ζ i ^ (d i + 1))⁻¹) * ∏ i, (y i) ^ (d i)) * F ζ) =
        (fun ζ => (∏ i, (y i) ^ (d i)) * ((∏ i, (ζ i ^ (d i + 1))⁻¹) * F ζ)) from by
          funext ζ; ring,
      torusIntegral_const_mul]
    simp only [smul_eq_mul]
    ring
  rw [← hfun]
  exact hB.const_smul ((2 * ↑Real.pi * Complex.I)⁻¹ ^ m)

theorem torusIntegrable_kernel {ρ : ℝ} (hρ : 0 < ρ) {F : (Fin m → ℂ) → ℂ} (hF : Continuous F)
    (d : Fin m →₀ ℕ) :
    TorusIntegrable (fun ζ => (∏ i, (ζ i ^ (d i + 1))⁻¹) • F ζ) (0 : Fin m → ℂ) fun _ ↦ ρ := by
  have := torusIntegrable_cauchyTerm hρ hF.continuousOn (fun _ => 1) d
  simpa only [one_pow, Finset.prod_const_one, mul_one, smul_eq_mul] using this

theorem cauchyCoeff_add {ρ : ℝ} (hρ : 0 < ρ) {F G : (Fin m → ℂ) → ℂ} (hF : Continuous F)
    (hG : Continuous G) (d : Fin m →₀ ℕ) :
    cauchyCoeff ρ (fun z => F z + G z) d = cauchyCoeff ρ F d + cauchyCoeff ρ G d := by
  rw [cauchyCoeff, cauchyCoeff, cauchyCoeff, ← smul_add,
    ← torusIntegral_add (torusIntegrable_kernel hρ hF d) (torusIntegrable_kernel hρ hG d)]
  simp only [smul_add]

theorem cauchyCoeff_smul (ρ : ℝ) (a : ℂ) (F : (Fin m → ℂ) → ℂ) (d : Fin m →₀ ℕ) :
    cauchyCoeff ρ (fun z => a * F z) d = a * cauchyCoeff ρ F d := by
  rw [cauchyCoeff, cauchyCoeff]
  simp only [smul_eq_mul]
  rw [show (fun ζ : Fin m → ℂ => (∏ i, (ζ i ^ (d i + 1))⁻¹) * (a * F ζ)) =
      fun ζ => a * ((∏ i, (ζ i ^ (d i + 1))⁻¹) * F ζ) from by funext ζ; ring,
    torusIntegral_const_mul]
  ring

/-- Cauchy's estimate. -/
theorem norm_cauchyCoeff_le {ρ : ℝ} (hρ : 0 < ρ) {F : (Fin m → ℂ) → ℂ} {M : ℝ}
    (hM : ∀ ζ : Fin m → ℂ, ‖ζ‖ ≤ ρ → ‖F ζ‖ ≤ M) (d : Fin m →₀ ℕ) :
    ‖cauchyCoeff ρ F d‖ ≤ M / ρ ^ d.degree := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hρ.le))
  have hbound : ∀ θ : Fin m → ℝ,
      ‖(∏ i, (torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ i ^ (d i + 1))⁻¹) •
        F (torusMap (0 : Fin m → ℂ) (fun _ ↦ ρ) θ)‖ ≤ (∏ i, (ρ ^ (d i + 1))⁻¹) * M := by
    intro θ
    rw [norm_smul, norm_prod]
    rw [Finset.prod_congr rfl fun i _ => by rw [norm_inv, norm_pow, norm_torusMap_apply hρ]]
    exact mul_le_mul_of_nonneg_left (hM _ (norm_torusMap hρ θ))
      (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (pow_nonneg hρ.le _))
  have h := norm_torusIntegral_le_of_norm_le_const
    (f := fun ζ => (∏ i, (ζ i ^ (d i + 1))⁻¹) • F ζ) (c := 0) (R := fun _ ↦ ρ) hbound
  rw [cauchyCoeff, norm_smul, norm_pow, norm_inv]
  have h2π : ‖2 * ↑Real.pi * Complex.I‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2π]
  have hprod : ∏ i : Fin m, (ρ ^ (d i + 1))⁻¹ = (ρ ^ d.degree * ρ ^ m)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finsupp.degree_eq_sum]
    congr 1
    simp only [pow_succ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  have habs : ∏ _i : Fin m, |ρ| = ρ ^ m := by
    simp [abs_of_pos hρ]
  rw [hprod, habs] at h
  have hπ : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ ^ m * ‖∯ ζ in T((0 : Fin m → ℂ), fun _ ↦ ρ),
        (∏ i, (ζ i ^ (d i + 1))⁻¹) • F ζ‖
      ≤ (2 * Real.pi)⁻¹ ^ m * ((2 * Real.pi) ^ m * ρ ^ m * ((ρ ^ d.degree * ρ ^ m)⁻¹ * M)) := by
        gcongr
    _ = M / ρ ^ d.degree := by
        have hπ' : 2 * Real.pi ≠ 0 := hπ.ne'
        have hρ' : ρ ≠ 0 := hρ.ne'
        rw [inv_pow]
        field_simp

/-- **Schwarz lemma** on a polydisc. -/
theorem norm_le_of_cauchyCoeff_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {F : (Fin m → ℂ) → ℂ}
    (hF : Differentiable ℂ F) {M : ℝ} (hM : ∀ ζ : Fin m → ℂ, ‖ζ‖ ≤ ρ → ‖F ζ‖ ≤ M) {T : ℕ}
    (h0 : ∀ d : Fin m →₀ ℕ, (∀ i, d i < T) → cauchyCoeff ρ F d = 0) {y : Fin m → ℂ}
    (hy : ‖y‖ ≤ ρ / 4) : ‖F y‖ ≤ 2 ^ m * M / 2 ^ T := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hρ.le))
  have hyi : ∀ i, ‖y i‖ ≤ ρ / 4 := fun i => (norm_le_pi_norm y i).trans hy
  have hsum := hasSum_cauchyCoeff hρ hF (fun i => (hyi i).trans_lt (by linarith))
  have hgeo : HasSum (fun d : Fin m →₀ ℕ => ∏ i, ((1 : ℝ) / 2) ^ d i) (2 ^ m) := by
    have := hasSum_multiGeometric m (fun _ => ((1 : ℝ) / 2 : ℂ))
      (fun _ => by norm_num)
    have h2 : (∏ _i : Fin m, (1 - ((1 : ℝ) / 2 : ℂ))⁻¹) = ((2 ^ m : ℝ) : ℂ) := by
      push_cast
      norm_num
    rw [h2] at this
    exact Complex.hasSum_ofReal.mp (by simpa using this)
  have hgeo' := hgeo.mul_left (M / 2 ^ T)
  refine (hsum.norm_le_of_bounded hgeo' fun d => ?_).trans_eq (by ring)
  by_cases hd : ∀ i, d i < T
  · rw [h0 d hd, zero_mul, norm_zero]
    positivity
  · push Not at hd
    obtain ⟨i₀, hi₀⟩ := hd
    have hdeg : T ≤ d.degree := by
      rw [Finsupp.degree_eq_sum]
      exact hi₀.trans (Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ i₀))
    rw [norm_mul, norm_prod]
    have hprod : ∏ i, ‖y i ^ d i‖ ≤ (ρ / 4) ^ d.degree := by
      rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      gcongr with i
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hyi i) _
    have hgeoi : ∏ i, ((1 : ℝ) / 2) ^ d i = ((1 : ℝ) / 2) ^ d.degree := by
      rw [Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]
    rw [hgeoi]
    calc ‖cauchyCoeff ρ F d‖ * ∏ i, ‖y i ^ d i‖
        ≤ M / ρ ^ d.degree * (ρ / 4) ^ d.degree :=
          mul_le_mul (norm_cauchyCoeff_le hρ hM d) hprod
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = M * ((1 : ℝ) / 2) ^ d.degree * ((1 : ℝ) / 2) ^ d.degree := by
          have hρ' : ρ ≠ 0 := hρ.ne'
          rw [mul_assoc M, ← mul_pow, show (1 : ℝ) / 2 * (1 / 2) = ρ / 4 / ρ by
            field_simp; norm_num, div_pow (ρ / 4)]
          field_simp
      _ ≤ M * ((1 : ℝ) / 2) ^ T * ((1 : ℝ) / 2) ^ d.degree :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdeg) hM0) (by positivity)
      _ = M / 2 ^ T * ((1 : ℝ) / 2) ^ d.degree := by
          rw [one_div, inv_pow]
          ring

end S4

end

end SectionConjecture.Masser
