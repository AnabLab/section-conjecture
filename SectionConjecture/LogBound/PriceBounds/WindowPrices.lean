import SectionConjecture.LogBound.PriceBounds.WindowCalendar
import SectionConjecture.LogBound.MarkedCatalogue.EntryGates

/-!
# Pricing the exact rounded number of windows

Proof-PrescribedRows §3, trchoice 351. The raw restoring weight
is the row count times the window count. The allowed normalization
can use a quadratic upper bound in the ratio of the two scales.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open HodgeBounds.FourierGates Construction WindowRounding CostedLists MarkedCatalogue
open Schanuel.Pairing

namespace WindowCalendar

variable {r : Regime} {k s : ℝ} {U : Ultrafilter ℕ} {m : ℕ}

/-- Uniformly over every allowed depth, the window count eventually
exceeds any fixed bound. This uses the lower edge of the interval. -/
theorem eventually_wide (r : Regime) (N : ℕ) :
    ∀ᶠ k in atTop, ∀ s ≤ r.βmax, ∀ P ∈ Options k (k ^ s) r.lo r.hi, N < P := by
  have hH : 0 < r.lo := r.thresholds.choose_spec.choose_spec.1
  have hθ : 0 < r.hi := r.thresholds.choose_spec.choose_spec.2.1
  have hg := tendsto_rpow_atTop (sub_pos.mpr r.upper)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hg.eventually_ge_atTop ((N : ℝ) / (r.lo / (2 * r.hi)))] with k hk hv s hs P hp
  have hk' := zero_lt_one.trans_le hk
  have h : (N : ℝ) ≤ r.lo / (2 * r.hi) * k ^ (1 - s) :=
    (div_le_iff₀' (by positivity : 0 < r.lo / (2 * r.hi))).mp
      (hv.trans (Real.rpow_le_rpow_of_exponent_le hk (by linarith only [hs])))
  rw [Real.rpow_sub hk', Real.rpow_one, div_mul_div_comm] at h
  exact_mod_cast h.trans_lt hp.2.1

/-- A linear estimate on the actual count, before or after fixing it
on the cloud. -/
theorem count_le {P : ℕ} (hp : P ∈ Options k (k ^ s) r.lo r.hi) :
    (P : ℝ) ≤ 2 * r.lo / r.hi * (k / k ^ s) := by
  rw [div_mul_div_comm]
  exact hp.2.2.le

variable {v : WindowCalendar r k s}

theorem square_le (v : WindowCalendar r k s) {P : ℕ}
    (hp : P ∈ Options k (k ^ s) r.lo r.hi) :
    (P : ℝ) ≤ 2 * r.lo / r.hi * (k / k ^ s) ^ 2 := by
  have hH : 0 < r.lo := r.thresholds.choose_spec.choose_spec.1
  have hθ : 0 < r.hi := r.thresholds.choose_spec.choose_spec.2.1
  have hk := zero_lt_one.trans v.large
  have hr : 1 ≤ k / k ^ s := (one_le_div (Real.rpow_pos_of_pos hk _)).mpr
    ((Real.rpow_le_rpow_of_exponent_le v.large.le
      (v.exponent.trans r.upper.le)).trans_eq (Real.rpow_one _))
  refine (count_le (r := r) hp).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (le_self_pow₀ hr (by decide : 2 ≠ 0))

variable {α : Type} (u w : Term α) {A : ℝ} {E : Envelope}

/-- A single bound on the scaled fee suffices for every raw entry
of the prescribed program, before choosing the cloud. -/
theorem normalization (v : WindowCalendar r k s) (m : ℕ) (hA : 0 < A)
    (hfee : 5 * Output.Family.weight u w (2 * r.lo / r.hi) ≤ A * E.F) :
    ∀ᶠ b in atTop, MarkedCatalogue.normalization A
      (Output.Family.weight u w (((v.raw m).window b : ℕ) : ℝ)) ≤ E.F * (k / k ^ s) ^ 2 := by
  filter_upwards [v.picks m] with b hb
  exact weight_normalization_le u w v.large.le (v.exponent.trans r.upper.le) hA
    (v.square_le hb.1) hfee

namespace BoardAt

variable (a : v.BoardAt m U)

/-- The arithmetic and geometric restoring weights agree exactly. -/
theorem weight :
    ∀ᶠ b in U, Output.Family.weight u w (((v.raw m).window b : ℕ) : ℝ) =
      Output.Family.weight u w a.board.P := by
  filter_upwards [a.stable] with b hb
  rw [hb]
  rfl

theorem normalization (hA : 0 < A)
    (hfee : 5 * Output.Family.weight u w (2 * r.lo / r.hi) ≤ A * E.F) :
    MarkedCatalogue.normalization A (Output.Family.weight u w a.board.P) ≤
      E.F * (k / k ^ s) ^ 2 :=
  weight_normalization_le u w v.large.le (v.exponent.trans r.upper.le) hA
    (v.square_le a.options) hfee

end BoardAt
end WindowCalendar
end
end SectionConjecture.LogBound.PriceBounds
