import SectionConjecture.LogBound.MixedCoefficients.Layer
import SectionConjecture.LogBound.MixedCoefficients.Directions
import SectionConjecture.LogBound.MixedCoefficients.Convergence

/-!
# Mixed estimates from the one-variable Cauchy bounds

Theorem C.2 (`thm:many`), equation `eq:rbound`. Applying the
line estimate to all unit directions yields the bound for every
mixed coefficient. Clearing poles gives a normally convergent
series on every smaller closed polydisk.
-/

namespace SectionConjecture.LogBound.MixedCoefficients

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places PadicSchanuel
open scoped Classical

variable {m : ℕ}

variable {w p : Fin m → ℕ} {c : (Fin m → ℕ) → ℂ} {v : FinitePlace}
  {r s B : ℝ}

/-- No factor depending on the size of the layer is lost. -/
theorem LineBound.mixed (h : LineBound w p c v r B)
    (hw : ∀ i, 0 < w i) (hr : 0 < r) (hB : 0 ≤ B) : Bound w p c v r B := by
  intro a
  rw [← slice_coeff hw p c a, ← le_div_iff₀ (by positivity)]
  apply coefficient_bound v _ (by positivity)
  intro u hu
  rw [eval_slice, le_div_iff₀ (by positivity)]
  exact h (degree w a) u hu

/-- Pass to the series with the poles cleared. The pole contributes
only its fixed power of the radius to the common bound. -/
theorem Bound.cleared (h : Bound w p c v r B) (hr : 0 < r) (a : Fin m → ℕ) :
    v.abv (c a) * r ^ degree w a ≤ B * r ^ degree w p := by
  have ha := h a
  rwa [zpow_sub₀ hr.ne', zpow_natCast, zpow_natCast, ← mul_div_assoc,
    div_le_iff₀ (by positivity)] at ha

/-- The summed real majorant controls the terms uniformly for
coordinates of absolute value at most s raised to their weight. -/
theorem Bound.converges (h : Bound w p c v r B) (hw : ∀ i, 0 < w i)
    (hs : 0 ≤ s) (hr : s < r) (hB : 0 ≤ B) :
    Summable (fun a => v.abv (c a) * s ^ degree w a) := by
  have hr' := hs.trans_lt hr
  exact normal hw (fun _ => v.abv.nonneg _) hs hr (by positivity) (h.cleared hr')

/-- The two series assertions follow from the same family of line
bounds, also when there are no punctured variables. -/
theorem LineBound.estimates (h : LineBound w p c v r B) (hw : ∀ i, 0 < w i)
    (hr : 0 < r) (hB : 0 ≤ B) :
    Bound w p c v r B ∧ ∀ s, 0 ≤ s → s < r →
      Summable (fun a => v.abv (c a) * s ^ degree w a) := by
  have b := h.mixed hw hr hB
  exact ⟨b, fun _ hs hsr => b.converges hw hs hsr hB⟩

/-- Absolute convergence of the cleared series at a point of a
smaller closed polydisk, measured with the transported absolute value. -/
theorem Bound.absolute (h : Bound w p c v r B) (hw : ∀ i, 0 < w i)
    (hs : 0 ≤ s) (hr : s < r) (hB : 0 ≤ B)
    (z : Fin m → ℂ) (hz : ∀ i, v.abv (z i) ≤ s ^ w i) :
    Summable (fun a => v.abv (c a * ∏ i, z i ^ a i)) := by
  refine Summable.of_nonneg_of_le (fun _ => v.abv.nonneg _) ?_ (h.converges hw hs hr hB)
  intro a
  rw [map_mul, map_prod, degree, ← Finset.prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left _ (v.abv.nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _)
  intro i _
  rw [map_pow, pow_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) (hz i) _

end
end SectionConjecture.LogBound.MixedCoefficients
