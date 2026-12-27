import SectionConjecture.LogBound.Coding.Brackets
import SectionConjecture.LogBound.MovingGates.GroundSeries

/-!
# One price for the brackets of both changes

Trperiod 886–921 and pocode 121–142. The variation in the series
can enter the constant term of the logarithmic bound. The slope and
the bound on the number of logarithms are fixed. Use the p-free lcm
to that fixed power for the entire list.
-/

namespace SectionConjecture.LogBound.Coding.Brackets

noncomputable section

open MvPolynomial Real Finset MovingGates.Radial
open OAI.NumberTheory.Transcendence Arith PeriodBounds
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {F : Type} [Field F] [NumberField F]
  (ι : F →+* qbar) {p : Nat.Primes} {b : ℕ} {B L : ℝ} {f : PowerSeries F}

/-- A uniform cost per unit of the cutoff scale. -/
def price (F : Type) [Field F] [NumberField F] (b : ℕ) (A L : ℝ) : ℝ :=
  7 * b + Fintype.card (F →ₐ[ℚ] ℂ) + 1 + A + L

/-- The cost is nonnegative for nonnegative growth parameters. -/
theorem price_nonneg {A : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) : 0 ≤ price F b A L := by
  unfold price
  positivity

private theorem total (S : Type) (n : ℕ) (hL : 0 ≤ L) (ha : Arch B L (PowerSeries.map ι f)) :
    (∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom (bracket S f n)‖) ≤
      exp (Fintype.card (F →ₐ[ℚ] ℂ) + (n + (B + L * n))) := by
  rw [exp_add]
  refine (sum_le_card_nsmul _ _ _ (fun σ _ => bound S f n σ hL
    (Arch.conjugate ι ha σ))).trans ?_
  rw [card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (add_one_le_exp _)) (exp_pos _).le

/-- Bounds required for the input of the extra finite encoder.
Everything is measured before the fixed integral basis expansion. -/
theorem priced (S : Type) {t A : ℝ} (ht : 1 ≤ t) (hA : 0 ≤ A) (hB : B ≤ A * t)
    (hL : 0 ≤ L) (hd : Clears p b (PowerSeries.map ι f)) (ha : Arch B L (PowerSeries.map ι f)) :
    let D := multiplier p ⌊t⌋₊ ^ b
    let P := bracket S f ⌊t⌋₊
    let c := price F b A L
    0 < D ∧ p.val.Coprime D ∧ (∀ m, IsIntegral ℤ (D * P.coeff m)) ∧
      (P.totalDegree : ℝ) ≤ c * t ∧ log D ≤ c * t ∧
      D * (∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom P‖) ≤ exp (c * t) := by
  intro D P c
  have hD : 0 < D := pow_pos (multiplier_pos ..) _
  have ht' := zero_le_one.trans ht
  have hn := Nat.floor_le ht'
  have hp : log D ≤ 7 * b * t := by
    refine (log_multiplier p _ b).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) b)]
  have hc := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (F →ₐ[ℚ] ℂ))) ht
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) ht'
  have h2 := mul_nonneg hA ht'
  have h3 := mul_nonneg hL ht'
  have h4 := Nat.cast_nonneg (α := ℝ) (Fintype.card (F →ₐ[ℚ] ℂ))
  refine ⟨hD, coprime_multiplier .., integral S f _ (fun _ => ground_clear ι hd), ?_, ?_, ?_⟩
  · refine (Nat.cast_le.mpr (degree S f _)).trans (hn.trans ?_)
    unfold c price
    linarith only [h1, h2, h3, hc, h4]
  · refine hp.trans ?_
    unfold c price
    linarith only [ht', h2, h3, hc, h4]
  · refine (mul_le_mul_of_nonneg_left (total ι S _ hL ha) (Nat.cast_nonneg D)).trans ?_
    conv_lhs =>
      lhs
      rw [← exp_log (by positivity : 0 < (D : ℝ))]
    rw [← exp_add, exp_le_exp]
    unfold c price
    linarith only [hp, hc, hn, hB, mul_le_mul_of_nonneg_left hn hL]

end
end SectionConjecture.LogBound.Coding.Brackets
