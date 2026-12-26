import SectionConjecture.LogBound.MovingGates.RadialArc

/-!
# The local price after putting in the actual arguments

Trchoice 6–9 and 46–60. The sampling and cusp coordinates keep
their original price. The archimedean integration loss vanishes.
Only the new arguments pay for displacement and truncation.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MovingGates.LocalPrice

open OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds VolumeComparison Puiseux Arith Real
open CompositeHeights (Airy)
open scoped Classical

variable {A J : Type} (I : Type) [Fintype I] (w : Ink A)
  (C B : Airy qbar) (n : ℕ) (τ : qbar →+* ℂ)

/-- At infinity the integration charge in the powered time arc is zero. -/
theorem radial (p : Nat.Primes) (c : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Radial.slope p c hH n (Emb.ofCompleted none τ) = Radial.archRate p c H := by
  let v := Emb.ofCompleted none τ
  change v.arch _ + Radial.loss n v = _
  rw [Radial.loss_arch n (show v.base = none from rfl), add_zero]
  rfl

theorem newRate_arch :
    let v := Emb.ofCompleted none τ
    newRate I w C B n v =
      B v + (C v + 1 + (geo (fun _ : I => 1) (fun _ => 1) + w.s v) +
        log ((n : ℝ) + 2)) := by
  intro v
  change B v + (C v + infinity v.base + (v.arch _ + w.s v) + v.arch _) = _
  rfl

/-- The degree may be the floor of k². -/
theorem truncation {k : ℝ} (hk : 1 ≤ k) (hn : (n : ℝ) ≤ k ^ 2) :
    log ((n : ℝ) + 2) ≤ 2 * (1 + log k) := by
  have hp : 0 < k := lt_of_lt_of_le one_pos hk
  refine le_trans (log_le_log (by positivity)
    (show (n : ℝ) + 2 ≤ 3 * k ^ 2 by nlinarith)) ?_
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- The same constant works for every band satisfying the displayed
input estimates. The growth scale a can be a fixed polylogarithm. -/
theorem slope_bound {k a D H : ℝ} (hk : 1 ≤ k) (hn : (n : ℝ) ≤ k ^ 2)
    (ha : 1 + log k ≤ a) (hD : 0 ≤ D)
    (hw : w.s (Emb.ofCompleted none τ) ≤ D)
    (hh : B (Emb.ofCompleted none τ) + C (Emb.ofCompleted none τ) +
      geo (fun _ : I => 1) (fun _ => 1) ≤ H * a) :
    newRate I w C B n (Emb.ofCompleted none τ) ≤ (H + D + 3) * a := by
  have ha' : 1 ≤ a := by linarith [log_nonneg hk]
  rw [newRate_arch]
  linarith only [hh, hw, ha, ha', truncation n hk hn, le_mul_of_one_le_right hD ha']

variable (s : Subst A J qbar) (T : Option Nat.Primes → Finset J)

/-- The kept axes, zero-price axes, and all remaining axes are tested
separately. No lower bound for the new slopes is used on a kept axis. -/
theorem room {D R : ℝ} (W : J → ℝ)
    (hw : w.s (Emb.ofCompleted none τ) ≤ D)
    (hs : newRate I w C B n (Emb.ofCompleted none τ) ≤ R)
    (hkeep : ∀ i ∉ s.moved, D < W (s.ι i))
    (hzero : ∀ j ∈ T none, 0 < W j)
    (hnew : ∀ j, (∀ i ∉ s.moved, s.ι i ≠ j) → j ∉ T none → R < W j) :
    ∀ j, (s.after I w C B n T).h (Emb.ofCompleted none τ) j < W j := by
  intro j
  by_cases h : ∃ i, i ∉ s.moved ∧ s.ι i = j
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Subst.after_kept _ _ _ _ _ _ _ _ _ hi]
    exact lt_of_le_of_lt ((w.hs _ i).trans hw) (hkeep i hi)
  change (if hj : ∃ i, i ∉ s.moved ∧ s.ι i = j then w.h _ hj.choose
    else if j ∈ T none then 0 else newRate I w C B n (Emb.ofCompleted none τ)) < W j
  rw [dite_eq_right h]
  split
  · exact hzero _ ‹_›
  · exact lt_of_le_of_lt hs (hnew j (fun i hi he => h ⟨i, hi, he⟩) ‹_›)

open Filter

/-- Compare with a single positive power below all admitted depths.
This cutoff is before the particular band or height is given. -/
theorem below_power (m : ℕ) {H c t : ℝ} (hH : 0 ≤ H) (hc : 0 < c) (ht : 0 < t) :
    ∀ᶠ k : ℝ in atTop, H * (1 + log k) ^ m < c * k ^ t := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) ht).const_mul_left (H * 2 ^ m)
  filter_upwards [h.bound (half_pos hc), eventually_ge_atTop (exp 1)] with k he hk
  have hp : 0 < k := (exp_pos _).trans_le hk
  have hl : 1 ≤ log k := (le_log_iff_exp_le hp).mpr hk
  have hn := zero_le_one.trans hl
  change ‖H * 2 ^ m * (log k ^ (m : ℝ))‖ ≤ c / 2 * ‖k ^ t‖ at he
  rw [rpow_natCast, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at he
  calc
    _ ≤ H * (2 * log k) ^ m := by gcongr; linarith
    _ = H * 2 ^ m * log k ^ m := by rw [mul_pow, mul_assoc]
    _ ≤ c / 2 * k ^ t := he
    _ < _ := mul_lt_mul_of_pos_right (half_lt_self hc) (by positivity)

/-- At the archimedean place, control *all* coordinates through
the post-substitution main slope. No depth condition is needed here
at any of the other embeddings. -/
theorem eventual_price {D H c t : ℝ} (m : ℕ) (hm : 0 < m) (hD : 0 ≤ D)
    (hH : 0 ≤ H) (hc : 0 < c) (ht : 0 < t) :
    ∀ᶠ k : ℝ in atTop, ∀ {A J I : Type} [Fintype I] (s : Subst A J qbar)
      (w : Ink A) (C B : Airy qbar) (n : ℕ) (T : Option Nat.Primes → Finset J)
      (τ : qbar →+* ℂ),
      let v := Emb.ofCompleted none τ
      (n : ℝ) ≤ k ^ 2 → w.s v ≤ D →
      B v + C v + geo (fun _ : I => 1) (fun _ => 1) ≤ H * (1 + log k) ^ m →
      (s.after I w C B n T).s v < k ∧
      ∀ W : J → ℝ, (∀ i ∉ s.moved, D < W (s.ι i)) →
        (∀ j ∈ T none, 0 < W j) →
        (∀ j, (∀ i ∉ s.moved, s.ι i ≠ j) → j ∉ T none → c * k ^ t ≤ W j) →
        ∀ j, (s.after I w C B n T).h v j < W j := by
  have hs : 0 ≤ H + D + 3 := by positivity
  filter_upwards [eventually_ge_atTop 1, below_power m hs hc ht,
    below_power m hs one_pos one_pos] with k hk h₁ h₂
  intro A J I _ s w C B n T τ v hn hw hh
  have ha : 1 + log k ≤ (1 + log k) ^ m := by
    exact le_self_pow₀ (by linarith [Real.log_nonneg hk]) hm.ne'
  have h := slope_bound I w C B n τ hk hn ha hD hw hh
  rw [rpow_one, one_mul] at h₂
  refine ⟨h.trans_lt h₂, fun W hkeep hz hnew => room I w C B n τ s T W hw h hkeep hz ?_⟩
  exact fun j hj ht => h₁.trans_le (hnew j hj ht)

end SectionConjecture.LogBound.MovingGates.LocalPrice
