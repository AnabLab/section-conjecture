import SectionConjecture.LogBound.LocalSplitting.CentredSeries
import SectionConjecture.LogBound.MovingGates.ArcChange

/-!
# Sums of norms for the physical arc

Trperiod 779–848 and 982–1013. Bound the truncation at roots of the
time and error variables by an ordinary geometric series. No lower
bound on an error is required.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize
open Real (exp)

open PeriodBounds MarkedCharts

section Sums

variable {J K W : Type} [Fintype J] [Field K] [NormedField W]
  {σ : K →+* W} {z : J → W}

theorem termNorm_add_le {f g : Puiseux J K} (hf : Absolute σ z f) (hg : Absolute σ z g) :
    termNorm σ z (f + g) ≤ termNorm σ z f + termNorm σ z g := by
  unfold termNorm
  rw [← hf.summable.tsum_add hg.summable]
  refine (hf.add hg).summable.tsum_le_tsum (fun i => ?_) (hf.summable.add hg.summable)
  simpa only [term, HahnSeries.coeff_add, map_add, add_mul] using
    norm_add_le (term σ z f i) (term σ z g i)

theorem termNorm_sum_le (s : Finset ℕ) (f : ℕ → Puiseux J K)
    (hf : ∀ i, Absolute σ z (f i)) :
    termNorm σ z (∑ i ∈ s, f i) ≤ ∑ i ∈ s, termNorm σ z (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [termNorm, term]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (termNorm_add_le (hf i) (absolute_sum _ _ fun j _ => hf j)).trans
      (add_le_add le_rfl ih)

end Sums

variable {J W : Type} [Fintype J] [NormedField W] (σ : qbar →+* W) (z : J → W)
  (e : J → ℕ+) (t r : J)

theorem power_norm :
    Absolute σ z (Axes.power e r) ∧ termNorm σ z (Axes.power e r) = ‖z r‖ ^ (e r : ℕ) := by
  rw [Axes.power, MvPowerSeries.X_pow_eq, sew_monomial]
  refine ⟨absolute_single _ (fun j _ => Sew.extend_nonneg _ j), ?_⟩
  rw [termNorm_single, Sew.mon_extend_single, map_one, norm_one, one_mul, norm_pow]

/-- A bound in terms of the ordinary coordinate norms, independent of
the truncation n and of all root orders. -/
theorem corrected_norm (n : ℕ) (c : ℕ → qbar) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ m, ‖σ (c m)‖ ≤ B) (ht : ‖z t‖ ^ (e t : ℕ) < 1) :
    Absolute σ z (Axes.corrected e t r n c) ∧
      termNorm σ z (Axes.corrected e t r n c) ≤
        B * (1 - ‖z t‖ ^ (e t : ℕ))⁻¹ + ‖z r‖ ^ (e r : ℕ) := by
  let f (m : ℕ) := sew J qbar (MvPowerSeries.C (c m) *
    (MvPowerSeries.X t ^ (e t : ℕ)) ^ m)
  have hf (m) : Absolute σ z (f m) := by
    unfold f
    rw [arc_term, sew_monomial]
    exact absolute_single _ (fun j _ => Sew.extend_nonneg _ j)
  have hn (m) : termNorm σ z (f m) ≤ B * (‖z t‖ ^ (e t : ℕ)) ^ m := by
    unfold f
    rw [arc_term, sew_monomial, termNorm_single, Sew.mon_extend_single, norm_pow, pow_mul]
    exact mul_le_mul_of_nonneg_right (hc m) (by positivity)
  rw [Axes.corrected, map_add, map_sum]
  have ha := absolute_sum (Finset.range (n + 1)) f (fun i _ => hf i)
  obtain ⟨hr, he⟩ := power_norm σ z e r
  refine ⟨ha.add hr, (termNorm_add_le ha hr).trans (add_le_add ?_ he.le)⟩
  refine (termNorm_sum_le _ f hf).trans ((Finset.sum_le_sum fun i _ => hn i).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hB
  have hs := hasSum_geometric_of_lt_one (by positivity : 0 ≤ ‖z t‖ ^ (e t : ℕ)) ht
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ fun _ _ => by positivity

open Radial Ground
open PeriodBounds.MarkedSystems HodgeBounds PuiseuxBounds

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)

/-- The fixed scaling gives the same estimate at every embedding over p,
uniformly in the slot, time degree and targets. -/
theorem increment_bound (hL : 0 ≤ L) (o : Emb qbar) (ho : o.base = some p) (i : V) (m : ℕ) :
    ‖o.cHom (U.increment w c P y i m)‖ ≤ exp (-(c * Real.log p.val)) := by
  rw [Emb.norm_cHom, Rule.increment_eq]
  apply coeff_selected _ _ _ ho
  by_cases hm : 0 < m
  · have hg := grouped_bound _ (φ ∘ U.d) (U.digits ∘ y) (by positivity : 0 ≤ L + 1)
      U.nonneg (lifted_bound φ (w i) (P.growth i)) U.bound m o m hm le_rfl
    simpa [Emb.arch, ho] using hg
  · simp [show m = 0 by omega]

/-- Choose the scaling after fixing the time and the required radius.
The error can use the other half of this radius. -/
theorem exists_time_scale (p : Nat.Primes) {x : ℝ} (hx : x < 1) (R : ℝ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      exp (-(c * Real.log p.val)) * (1 - x)⁻¹ ≤ exp (-R) / 2 := by
  have hp : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hpos := sub_pos.mpr hx
  obtain ⟨c₀, hc⟩ := exists_nat_gt ((R + Real.log 2 - Real.log (1-x)) / Real.log p.val)
  refine ⟨c₀, fun c h => ?_⟩
  have hh := (div_lt_iff₀ hp).mp (hc.trans_le (Nat.cast_le.mpr h : (c₀ : ℝ) ≤ c))
  rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) hpos.ne',
    Real.log_exp, Real.log_exp]
  linarith

end SectionConjecture.LogBound.LocalSplitting
