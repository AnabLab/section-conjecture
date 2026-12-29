import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.Basic

/-!
# Subdivision of the integral on a marked loop

Each piece has its own parameter in the unit interval. Only its open
interior needs a density identity. This allows different formulas at
junctions, including a change of chart or a pause at a node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open MeasureTheory Set

/-- A local density determines the integral on the corresponding oriented
segment. We also recover integrability there from the local formula. -/
theorem integral_segment {f h : ℝ → ℂ} {a b : ℝ}
    (hi : IntervalIntegrable h volume 0 1)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, h t = (b - a) • f (a + (b - a) * t)) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = ∫ t in (0 : ℝ)..1, h t := by
  have eq : EqOn h (fun t => (b - a) • f (a + (b - a) * t)) (uIoo (0 : ℝ) 1) := by
    rw [uIoo_of_le zero_le_one]
    exact he
  constructor
  · by_cases e : b = a
    · simp [e]
    have hn : b - a ≠ 0 := sub_ne_zero.mpr e
    apply (IntervalIntegrable.comp_add_left_iff (c := a)).mp
    apply (IntervalIntegrable.comp_mul_left_iff hn).mp
    simpa only [sub_self, zero_div, div_self hn, Pi.smul_def, inv_smul_smul₀ hn]
      using (hi.congr_uIoo eq).smul (b - a)⁻¹
  · rw [intervalIntegral.integral_congr_uIoo eq, intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_add_mul]
    simp

/-- Sum a finite list of oriented contributions with adjacent endpoints. -/
theorem integral_contributions {f : ℝ → ℂ} {n : ℕ} (a : Fin (n + 1) → ℝ)
    (v : Fin n → ℂ)
    (h : ∀ r : Fin n, IntervalIntegrable f volume (a r.castSucc) (a r.succ) ∧
      (∫ t in a r.castSucc..a r.succ, f t) = v r) :
    IntervalIntegrable f volume (a 0) (a (Fin.last n)) ∧
      (∫ t in a 0..a (Fin.last n), f t) = ∑ r, v r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := ih (fun r => a r.castSucc) (fun r => v r.castSucc) (fun r => h r.castSucc)
    have z := h (Fin.last n)
    rw [Fin.sum_univ_castSucc]
    exact ⟨u.1.trans z.1, (intervalIntegral.integral_add_adjacent_intervals u.1 z.1).symm.trans
      (congrArg₂ (· + ·) u.2 z.2)⟩

/-- Read the entire integral from local densities, allowing arbitrary
values at the subdivision points. No global integrability input is needed. -/
theorem integral_subdivision {f : ℝ → ℂ} {n : ℕ} (a : Fin (n + 1) → ℝ)
    (a₀ : a 0 = 0) (a₁ : a (Fin.last n) = 1) (h : Fin n → ℝ → ℂ)
    (hi : ∀ r, IntervalIntegrable (h r) volume 0 1)
    (he : ∀ (r : Fin n) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      h r t = (a r.succ - a r.castSucc) • f (a r.castSucc + (a r.succ - a r.castSucc) * t)) :
    IntervalIntegrable f volume 0 1 ∧ (∫ t in (0 : ℝ)..1, f t) =
      ∑ r, ∫ t in (0 : ℝ)..1, h r t := by
  simpa only [a₀, a₁] using integral_contributions (f := f) a
    (fun r => ∫ t in (0 : ℝ)..1, h r t) (fun r => integral_segment (hi r) (he r))

/-- A smooth change of speed on a piece can be used to join parametrizations
with stationary ends. The local integral is still taken in the original
parameter, for example the exponential parameter on a node crossing. -/
theorem integral_segment_reparam {f h : ℝ → ℂ} {a b : ℝ} (ρ v : ℝ → ℝ)
    (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) (hu : MapsTo ρ (Icc 0 1) (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ρ (v t) t)
    (hc : ContinuousOn h (Icc 0 1))
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, v t • h (ρ t) = (b - a) • f (a + (b - a) * t)) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = ∫ t in (0 : ℝ)..1, h t := by
  have ct : ContinuousOn ρ (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have i := (hv.smul (hc.comp ct hu)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have e := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := 1) (f := ρ)
    (f' := v) (g := h) (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])
    (by rw [uIcc_of_le zero_le_one]; exact hc.mono hu.image_subset)
  rw [h₀, h₁] at e
  obtain ⟨i', e'⟩ := integral_segment (a := a) (b := b) (f := f) i he
  exact ⟨i', e'.trans e⟩

/-- Finite subdivision with an independent change of speed in each piece. -/
theorem integral_subdivision_reparam {f : ℝ → ℂ} {n : ℕ} (a : Fin (n + 1) → ℝ)
    (a₀ : a 0 = 0) (a₁ : a (Fin.last n) = 1) (h : Fin n → ℝ → ℂ)
    (ρ v : Fin n → ℝ → ℝ) (h₀ : ∀ r, ρ r 0 = 0) (h₁ : ∀ r, ρ r 1 = 1)
    (hu : ∀ r, MapsTo (ρ r) (Icc 0 1) (Icc 0 1))
    (hv : ∀ r, ContinuousOn (v r) (Icc 0 1))
    (hd : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (ρ r) (v r t) t)
    (hc : ∀ r, ContinuousOn (h r) (Icc 0 1))
    (he : ∀ (r : Fin n) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      v r t • h r (ρ r t) =
        (a r.succ - a r.castSucc) • f (a r.castSucc + (a r.succ - a r.castSucc) * t)) :
    IntervalIntegrable f volume 0 1 ∧ (∫ t in (0 : ℝ)..1, f t) =
      ∑ r, ∫ t in (0 : ℝ)..1, h r t := by
  simpa only [a₀, a₁] using integral_contributions (f := f) a
    (fun r => ∫ t in (0 : ℝ)..1, h r t) (fun r => integral_segment_reparam
      (ρ r) (v r) (h₀ r) (h₁ r) (hu r) (hv r) (hd r) (hc r) (he r))

end SectionConjecture.LogBound.PlaneTest
