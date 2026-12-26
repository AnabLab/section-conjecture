import SectionConjecture.LogBound.MovingGates.TimeSlope

/-!
# The common time estimate for the moving-gate substitution

Trperiod 798–846, 935–948, trchoice 42–60, and Proof-Displacement §§3–4.
Choose the scaling once. At a specified finite place keep the time slope
zero by using the resulting small coefficients. Elsewhere pay for radial
integration and the archimedean estimates of the digits, once for all the
moving-chart coordinates. Include the cost of summing the truncated series.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence
open Arith PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real Finset
open VolumeComparison Puiseux MarkedCharts
open CompositeHeights (Airy)

variable (p : Nat.Primes) (c : ℕ) {H : ℝ} (hH : 0 ≤ H) (n : ℕ)

/-- One scaling pays any fixed local loss simultaneously at all embeddings
above the chosen prime. This choice is independent of the truncation. -/
theorem exists_scale (C D : Airy qbar) :
    ∃ c : ℕ, ∀ v : Emb qbar, C v + D v ≤ c * log p.val := by
  obtain ⟨b, hb⟩ := (C.light.add D.light).bounded
  have hp : 0 < log p.val := log_pos (by exact_mod_cast p.property.one_lt)
  obtain ⟨c, hc⟩ := exists_nat_gt (b / log p.val)
  exact ⟨c, fun v => (le_abs_self _).trans ((hb v).trans ((div_lt_iff₀ hp).mp hc).le)⟩

include hH in
private theorem rate_nonneg : 0 ≤ archRate p c H := by
  unfold archRate
  positivity

/-- The time rate before composing with the moving chart. -/
def slope (hH : 0 ≤ H) (n : ℕ) : Airy qbar where
  val v := v.arch (archRate p c H) + loss n v
  nonneg v := add_nonneg (v.arch_nonneg (rate_nonneg p c hH)) ((loss_budget n).nonneg v)
  light := (Emb.light_arch _).add (loss_budget n).light

/-- Only the archimedean part of the rate depends on the initial scaling. -/
theorem slope_budget :
    Emb.Budget (slope p c hH n).val (archRate p c H + log n * (1 + log n)) :=
  (Emb.budget_arch (rate_nonneg p c hH)).add (loss_budget n)

/-- The two estimates for the numerators of the integrated forms, grouped
by radial degree after the integral digit substitution. -/
def Numerators (H : ℝ) (n : ℕ) (a : ℕ → ℕ → qbar) : Prop :=
  ∀ v : Emb qbar, ∀ m : ℕ, 0 < m → m ≤ n → ∀ j ∈ Icc 1 m,
    v.abv (a m j) ≤ exp (v.arch (H * m))

/-- All coefficients of the truncated time series are paid for by this
single slope. Its value at the specified prime will be discarded. -/
theorem coeff_le {a : ℕ → ℕ → qbar} (ha : Numerators H n a)
    (v : Emb qbar) {m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    v.abv (coeff p c a m) ≤ exp (slope p c hH n v * m) := by
  specialize ha v m hm hmn
  by_cases hv : v.base = none
  · simp only [slope, Emb.arch, hv, ite_true, loss_arch n hv, add_zero] at ha ⊢
    exact coeff_arch p c a hv ha
  · simp only [slope, Emb.arch, ite_eq_right hv, zero_add, exp_zero] at ha ⊢
    exact coeff_finite p c a hv hmn ha

variable (I : Type) [Fintype I] {A J Z : Type} (w : Ink A) (C : Airy qbar)

/-- One truncation through `k²`, including the displacement and the
archimedean summation charge, costs at most a fixed quadratic polynomial
in `1 + log k` in addition to the initial chart prices. -/
theorem newRate_square {d u : ℝ} (hw : Emb.Budget w.s.val d) (hu : Emb.Budget C.val u)
    (k : ℕ) (hk : 0 < k) :
    Emb.Budget (newRate I w C (slope p c hH (k ^ 2)) (k ^ 2)).val
      (archRate p c H + u + geo (fun _ : I => 1) (fun _ => 1) + d +
        4 * (1 + log k) ^ 2) := by
  apply (newRate_budget I w C _ _ hw (slope_budget p c hH _) hu).mono
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : log ((k : ℝ) ^ 2 + 2) ≤ 2 + 2 * log k := by
    calc
      _ ≤ log (3 * (k : ℝ) ^ 2) := log_le_log (by positivity) (by nlinarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
  linarith only [hle, log_natCast_nonneg k]

variable [Fintype Z] (s : Subst A J qbar) (T : Option Nat.Primes → Finset J)
  (e : J → ℕ+) (φ : Z ↪ J) (t b : Z)

/-- The actual powered time polynomial and independent error coordinate
satisfy the argument hypotheses of `Subst.fits_after`. The zero time slope
is preserved at all embeddings where it was requested. -/
theorem argument {a : ℕ → ℕ → qbar} (ha : Numerators H n a)
    (ht : φ t ∈ s.new) (hb : φ b ∈ s.new) (hbt : ∀ r, φ b ∉ T r)
    (hp : ∀ r, φ t ∈ T r → r = some p)
    (hsmall : ∀ v : Emb qbar, v.base = some p → C v + w.s v ≤ c * log p.val) :
    s.Argument I w C (slope p c hH n) n T e φ (Puiseux.rename φ (sew Z qbar
      ((∑ m ∈ range (n + 1), MvPowerSeries.C (coeff p c a m) *
        (MvPowerSeries.X t ^ (e (φ t) : ℕ)) ^ m) +
        MvPowerSeries.X b ^ (e (φ b) : ℕ)))) := by
  refine Or.inr ⟨t, b, coeff p c a, ht, hb, hbt, rfl, coeff_zero .., fun v => ?_⟩
  split
  · rename_i h
    have hv := hp v.base h
    refine ⟨by simp [hv], fun m hm hmn => ?_⟩
    have hnum := ha v m hm hmn
    simp only [Emb.arch, hv, reduceCtorEq, ite_false, exp_zero] at hnum
    refine (coeff_selected p c a hv hnum).trans (exp_le_exp.mpr (neg_le_neg ?_))
    simpa [displacementSlope, infinity, Emb.arch, hv] using hsmall v hv
  · exact fun _ hm hmn => coeff_le p c hH n ha v hm hmn

end
end SectionConjecture.LogBound.MovingGates.Radial
