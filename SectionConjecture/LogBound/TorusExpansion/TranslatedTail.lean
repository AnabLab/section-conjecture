import OAI.NumberTheory.ShaAV.Analytic.At
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Coefficients of a one-variable truncation at a displaced centre

First shrink the coefficient bound using the order of the discarded
terms, then take a Gauss bound on a smaller disc. Translation to an
interior point keeps the same Gauss bound on a disc around that point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion.TranslatedTail

open OAI.NumberTheory.RankCircuits.EC

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {r B a ρ : ℝ} {t : ℂ} {F G : PowerSeries ℂ} {g : (Unit → ℂ) → ℂ}

/-- All discarded powers contain at least N+1 copies of the shrink factor. -/
theorem gauss (N : ℕ) (hF : w∞.CoeffBound (fun _ : Unit => r) F B)
    (ha : 0 < a) (ha' : a < 1) :
    w∞.Gauss (fun _ : Unit => (1 / 2 : ℝ) * (a * r))
      (F - (PowerSeries.trunc (N + 1) F : PowerSeries ℂ)) (B * a ^ (N + 1) * 2) := by
  have h : w∞.CoeffBound (fun _ : Unit => a * r)
      (F - (PowerSeries.trunc (N + 1) F : PowerSeries ℂ)) (B * a ^ (N + 1)) := by
    intro d
    obtain ⟨i, rfl⟩ : ∃ i, d = Finsupp.single () i := ⟨_, Finsupp.unique_single d⟩
    rw [World.monomialValue_const, Finsupp.degree_single]
    change ‖PowerSeries.coeff i (F - (PowerSeries.trunc (N + 1) F : PowerSeries ℂ))‖ *
      (a * r) ^ i ≤ _
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    by_cases hi : i < N + 1
    · rw [ite_eq_left hi, sub_self, norm_zero, zero_mul]
      exact mul_nonneg hF.nonneg (pow_nonneg ha.le _)
    · have hc := hF (Finsupp.single () i)
      rw [World.monomialValue_const, Finsupp.degree_single] at hc
      change ‖PowerSeries.coeff i F‖ * r ^ i ≤ B at hc
      rw [ite_eq_right hi, sub_zero, mul_pow, mul_comm (a ^ i), ← mul_assoc]
      exact mul_le_mul hc (pow_le_pow_of_le_one ha.le ha'.le (le_of_not_gt hi))
        (pow_nonneg ha.le _) hF.nonneg
  have bound := h.gauss_shrink (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num [World.loss, Nat.card_eq_fintype_card] at bound ⊢
  exact bound

/-- The formal polynomial and its literal translate give the global
and local series of the same polynomial function. -/
theorem polynomial (r : ℝ) (t : ℂ) (P : Polynomial ℂ) :
    w∞.HasSeries (fun _ : Unit => r) (fun z => P.eval (z ())) (P : PowerSeries ℂ) ∧
    w∞.HasSeriesAt (fun z : Unit → ℂ => P.eval (z ())) (fun _ => t)
      (P.comp (Polynomial.X + Polynomial.C t) : PowerSeries ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add, Polynomial.add_comp]
    exact ⟨hp.1.add hq.1, hp.2.add hq.2⟩
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_add, add_comm (PowerSeries.X : PowerSeries ℂ) (PowerSeries.C t)]
    exact ⟨(w∞.hasSeries_C _ c).mul ((w∞.hasSeries_X _ ()).pow i),
      (w∞.hasSeriesAt_C _ c).mul ((w∞.hasSeriesAt_apply _ ()).pow i)⟩

/-- A global difference bound controls the actual Taylor coefficients,
including the constant, at the selected time. -/
theorem coeff (P : Polynomial ℂ) (glob : w∞.HasSeries (fun _ : Unit => r) g F)
    (loc : w∞.HasSeriesAt g (fun _ => t) G)
    (err : w∞.Gauss (fun _ : Unit => r) (F - (P : PowerSeries ℂ)) B)
    (hρ : 0 < ρ) (ht : ‖t‖ + ρ ≤ r) (i : ℕ) :
    ‖PowerSeries.coeff i G - (P.comp (Polynomial.X + Polynomial.C t)).coeff i‖ *
      ρ ^ i ≤ B := by
  obtain ⟨p, q⟩ := polynomial r t P
  have diff := glob.sub p
  have shift : ∀ z ∈ w∞.disc (fun _ : Unit => ρ),
      (fun _ => t) + z ∈ w∞.disc (fun _ => r) := by
    intro z hz l
    change ‖t + z l‖ < r
    exact (norm_add_le ..).trans_lt ((add_lt_add_right (show ‖z l‖ < ρ from hz l) ‖t‖).trans_le ht)
  have h := diff.analytic.gaussAt (B := B) (fun z hz => by
    rw [← diff.sum_eq hz]
    exact err.bound z hz) shift
  rw [(loc.sub q).seriesAt_eq] at h
  have hc := h.coeff_uniform hρ (Finsupp.single () i)
  rw [Finsupp.degree_single] at hc
  change ‖PowerSeries.coeff i (G -
    (P.comp (Polynomial.X + Polynomial.C t) : PowerSeries ℂ))‖ * ρ ^ i ≤ B at hc
  rw [map_sub, Polynomial.coeff_coe] at hc
  exact hc

/-- Upper bound for both the plain and the divided time bracket.
The power m is zero for the plain bracket and 2R−1 for the quotient. -/
theorem multiplied (N m : ℕ) (c : ℂ)
    (hF : w∞.CoeffBound (fun _ : Unit => r) F B)
    (ha : 0 < a) (ha' : a < 1)
    (glob : w∞.HasSeries (fun _ : Unit => 1 / 2 * (a * r)) g
      ((PowerSeries.X - PowerSeries.C c) ^ m * F))
    (loc : w∞.HasSeriesAt g (fun _ => t) G)
    (hρ : 0 < ρ) (ht : ‖t‖ + ρ ≤ 1 / 2 * (a * r)) (i : ℕ) :
    ‖PowerSeries.coeff i G -
       ((Polynomial.X + Polynomial.C t - Polynomial.C c) ^ m *
         (PowerSeries.trunc (N + 1) F).comp (Polynomial.X + Polynomial.C t)).coeff i‖ *
      ρ ^ i ≤ (1 / 2 * (a * r) + ‖c‖) ^ m * (B * a ^ (N + 1) * 2) := by
  let P := (Polynomial.X - Polynomial.C c) ^ m * PowerSeries.trunc (N + 1) F
  have diff : w∞.Gauss (fun _ : Unit => 1 / 2 * (a * r))
      ((PowerSeries.X - PowerSeries.C c) ^ m * F - (P : PowerSeries ℂ))
      ((1 / 2 * (a * r) + ‖c‖) ^ m * (B * a ^ (N + 1) * 2)) := by
    dsimp only [P]
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_X, Polynomial.coe_C, ← mul_sub]
    exact (((w∞.gauss_X _ ()).sub' (w∞.gauss_C _ c)).pow m).mul (gauss N hF ha ha')
  simpa only [P, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp] using coeff P glob loc diff hρ ht i

end SectionConjecture.LogBound.TorusExpansion.TranslatedTail
