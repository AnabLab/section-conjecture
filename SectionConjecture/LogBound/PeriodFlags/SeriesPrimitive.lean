import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# A formal primitive for a closed family of series

For a nonzero multi-index, lower any positive exponent and divide the
corresponding coefficient by that exponent. Closedness makes the result
independent of the choice. The constant coefficient is prescribed separately.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags

open MvPowerSeries
open Finsupp (single)

private theorem coeff_pderiv_at_pred {h : ℕ} (f : MvPowerSeries (Fin h) ℂ)
    (m : Fin h →₀ ℕ) (i : Fin h) (hi : m i ≠ 0) :
    coeff (m - single i 1) (pderiv i f) = coeff m f * (m i : ℂ) := by
  have hpos := Nat.one_le_iff_ne_zero.mpr hi
  have hle : single i 1 ≤ m := Finsupp.single_le_iff.mpr hpos
  rw [coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same,
    Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel]

/-- The coefficient of the common mixed partial with both exponents lowered. -/
private theorem primitive_coeff_exchange {h : ℕ} (F : Fin h → MvPowerSeries (Fin h) ℂ)
    (closed : ∀ i j, pderiv i (F j) = pderiv j (F i))
    (m : Fin h →₀ ℕ) (i j : Fin h) (hi : m i ≠ 0) (hj : m j ≠ 0) :
    coeff (m - single j 1) (F j) * (m i : ℂ) =
      coeff (m - single i 1) (F i) * (m j : ℂ) := by
  by_cases hij : i = j
  · rw [hij]
  have ei : (m - single j 1 : Fin h →₀ ℕ) i = m i := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, tsub_zero]
  have ej : (m - single i 1 : Fin h →₀ ℕ) j = m j := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij), tsub_zero]
  have e := congrArg (coeff (m - single j 1 - single i 1)) (closed i j)
  rw [coeff_pderiv_at_pred (F j) (m - single j 1) i (by rwa [ei]), tsub_right_comm,
    coeff_pderiv_at_pred (F i) (m - single i 1) j (by rwa [ej]), ei, ej] at e
  exact e

/-- The formal Poincaré lemma for a one-form with prescribed integration constant. -/
theorem exists_series_primitive {h : ℕ} (F : Fin h → MvPowerSeries (Fin h) ℂ)
    (closed : ∀ i j, pderiv i (F j) = pderiv j (F i)) (z : ℂ) :
    ∃ g : MvPowerSeries (Fin h) ℂ, constantCoeff g = z ∧ ∀ i, pderiv i g = F i := by
  have hc (m : Fin h →₀ ℕ) : ∃ c : ℂ, (m = 0 → c = z) ∧
      ∀ i, m i ≠ 0 → c * (m i : ℂ) = coeff (m - single i 1) (F i) := by
    by_cases hm : m = 0
    · subst m
      exact ⟨z, fun _ => rfl, fun i hi => (hi rfl).elim⟩
    obtain ⟨j, hj : m j ≠ 0⟩ := Finsupp.ne_iff.mp hm
    refine ⟨coeff (m - single j 1) (F j) / (m j : ℂ), fun he => (hm he).elim, ?_⟩
    intro i hi
    rw [div_mul_eq_mul_div₀, div_eq_iff (Nat.cast_ne_zero.mpr hj)]
    exact primitive_coeff_exchange F closed m i j hi hj
  let g : MvPowerSeries (Fin h) ℂ := fun m => (hc m).choose
  refine ⟨g, (hc 0).choose_spec.1 rfl, fun i => MvPowerSeries.ext fun n => ?_⟩
  rw [coeff_pderiv]
  have e := (hc (n + single i 1)).choose_spec.2 i (by simp)
  rw [add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one] at e
  exact e

end SectionConjecture.LogBound.PeriodFlags
