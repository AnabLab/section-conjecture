import SectionConjecture.LogBound.SheetField
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# From the two-place test to the arbitrary-degree ball bound

This is the hypothesis of S, Lemma `approx:ball` (lines 3196–3204),
for the centres selected by the Lean approximation theorem.
-/

open Filter Metric MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation
open OAI.NumberTheory.Transcendence.Arith (card_support_exp)

namespace SectionConjecture.LogBound.Approximation

variable {p m : ℕ} [Fact p.Prime]

/-- A coefficient maximum and a polydisc radius control the archimedean
value uniformly in both the degree and the chosen point. -/
theorem complex_bound {R d b : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b) {P : MvPolynomial (Fin m) ℤ}
    (hd : (P.totalDegree : ℝ) ≤ d) (hc : ∀ j, ‖P.coeff j‖ ≤ Real.exp b)
    {t : Fin m → ℂ} (ht : t ∈ ball 0 R) :
    Real.log ‖aeval t P‖ ≤ ((m : ℝ) + R) * d + b := by
  have ht' : ‖t‖ < R := by simpa [Metric.mem_ball] using ht
  have hz (i) : ‖t i‖ ≤ Real.exp R :=
    (norm_le_pi_norm t i).trans (ht'.le.trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp R)))
  have hdeg := (Nat.cast_nonneg _).trans hd
  by_cases hp : aeval t P = 0
  · rw [hp, norm_zero, Real.log_zero]
    positivity
  rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr hp)]
  have he (a : ℤ) : ‖algebraMap ℤ ℂ a‖ ≤ ‖a‖ := by
    simpa using norm_zsmul_le a (1 : ℂ)
  refine (norm_eval₂Hom_le_pow he (Real.one_le_exp hR) hz P).trans ?_
  rw [add_mul, add_right_comm (_ * d) _ b, Real.exp_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [norm_eq_sum, Real.exp_add]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hc i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using card_support_exp hd) (Real.exp_nonneg _)
  · rw [← Real.exp_nat_mul, mul_comm R, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hd hR

/-- A pointwise witness to the failure of the second inequality in
S, Lemma `approx:ball`. The first inequality is imposed coefficientwise. -/
def BallBound (a : Fin m → ℂ_[p]) (K δ : ℝ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ P : MvPolynomial (Fin m) ℤ, P ≠ 0 → P.totalDegree ≤ d →
    (∀ j, ‖P.coeff j‖ ≤ Real.exp (d * K ^ δ)) →
    ∃ s ∈ closedBall a (Real.exp (-2 * K)), Real.exp (-(d * K ^ (1 - δ))) < ‖aeval s P‖

theorem ball_bound {a : Fin m → ℂ_[p]} {r R θ K δ : ℝ} (ht : Test a r R θ)
    (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hK : 0 < K) (hr : r ≤ Real.exp (-2 * K))
    (hcost : (m : ℝ) + R + K ^ δ < θ * K ^ (1 - δ)) : BallBound a K δ := by
  intro d hd P hp hdeg hc
  obtain ⟨s, hs, hsi, t, htb, _, he⟩ := ht P hp
  refine ⟨s, ball_subset_closedBall (ball_subset_ball hr hs), ?_⟩
  have hi : AlgebraicIndependent ℤ s :=
    hsi.restrictScalars (algebraMap ℤ ℚ).injective_int
  have hn : aeval s P ≠ 0 := fun h => hp
    ((algebraicIndependent_iff_injective_aeval.mp hi) (h.trans (map_zero _).symm))
  rw [← Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hn)]
  by_contra! h
  have hc' := complex_bound hR (show 0 ≤ (d : ℝ) * K ^ δ by positivity) (Nat.cast_le.mpr hdeg) hc htb
  have hh := mul_le_mul_of_nonneg_left h hθ
  have hbig := mul_lt_mul_of_pos_right hcost (by exact_mod_cast (show 0 < d from hd) : 0 < (d : ℝ))
  linarith only [he, hc', hh, hbig]

/-- Convert the two-place exponents into the uniform arbitrary-degree
bound. No cutoff here depends on the polynomial degree. -/
theorem eventually_ball_bound {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} {idx : Fin m → ι}
    (f : Family x idx) :
    ∀ᶠ n in atTop, BallBound (x ∘ idx) (f.k n) (f.ξ / 4) := by
  have hξ := f.hξ.1
  let δ := f.ξ / 4
  have hδ : 0 < δ := by unfold δ; positivity
  have hg := (tendsto_rpow_atTop hδ).comp (scale_tendsto f)
  filter_upwards [hg.eventually (eventually_gt_atTop (max 2 (m + f.R)))] with n hn
  let K := (f.k n : ℝ)
  change max 2 (m + f.R) < K ^ δ at hn
  obtain ⟨h₂, h₃⟩ := max_lt_iff.mp hn
  have hk : 1 < K := by unfold K; exact_mod_cast f.k_large n
  have h0 : 0 < K := zero_lt_one.trans hk
  refine ball_bound (f.sheet n).test (zero_le_one.trans f.hR)
    (Real.rpow_nonneg h0.le _) h0 ?_ ?_
  · change Real.exp (-(K ^ (1 + 4 * f.ξ))) ≤ Real.exp (-2 * K)
    have h₄ := h₂.trans_le (Real.rpow_le_rpow_of_exponent_le hk.le
      (show δ ≤ 4 * f.ξ by unfold δ; linarith))
    rw [Real.exp_le_exp, Real.rpow_add h0, Real.rpow_one]
    linarith only [mul_lt_mul_of_pos_left h₄ h0]
  · change (m : ℝ) + f.R + K ^ δ < K ^ (f.ξ - 1) * K ^ (1 - δ)
    rw [← Real.rpow_add h0, show f.ξ - 1 + (1 - δ) = δ + 2 * δ by unfold δ; ring,
      Real.rpow_add h0]
    have h₄ := h₂.trans_le (Real.rpow_le_rpow_of_exponent_le hk.le
      (show δ ≤ 2 * δ by linarith))
    linarith only [h₃, mul_lt_mul_of_pos_left h₄ (Real.rpow_pos_of_pos h0 δ)]

end SectionConjecture.LogBound.Approximation
