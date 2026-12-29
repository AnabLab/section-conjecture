import SectionConjecture.LogBound.InternalSheets.Control
import SectionConjecture.LogBound.PriceRows.Block

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

open OAI.NumberTheory.Transcendence VolumeComparison Pivot

/-- An operator bound still holds after the bound is enlarged. -/
private theorem op_mono {Y Z : Type} [Fintype Y] [Fintype Z] {M : Matrix Y Z ℂ} {c c' : ℝ}
    (h : Schanuel.ThermalPrice.Op M c) (hc : c ≤ c') : Schanuel.ThermalPrice.Op M c' :=
  ⟨h.1.trans hc, fun u =>
    (h.2 u).trans (mul_le_mul_of_nonneg_right hc (Schanuel.ThermalPrice.eu_nonneg u))⟩

/-- Combine the two factors of a point operator and enlarge all the
bounds to the same rate on the trace scale. -/
theorem Bounds.atRate {α X : Type} [Fintype X] [DecidableEq X]
    {B : Scored.Bank X} {t : ℝ} {A C : Branch α} {T : Stack.Window B t A C}
    (d : Level) {a b ω σ R : ℝ}
    (h : Bounds T (Real.exp (a * d.R / d.lam) * Real.exp (b * d.R / d.lam)) ω σ)
    (hab : a + b ≤ R) (hw : ω ≤ Real.exp (R * d.R / d.lam)) (hs : σ ≤ R * d.R / d.lam) :
    Bounds T (Real.exp (R * d.R / d.lam)) (Real.exp (R * d.R / d.lam)) (R * d.R / d.lam) := by
  have hΓ : Real.exp (a * d.R / d.lam) * Real.exp (b * d.R / d.lam) ≤
      Real.exp (R * d.R / d.lam) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab d.R_pos.le) d.lam_pos.le
  exact
    { nonneg := (Real.exp_pos _).le
      gates := fun l => op_mono (h.gates l) hΓ
      inv := fun l => op_mono (h.inv l) hΓ
      proj := fun b => op_mono (h.proj b) hΓ
      wire := op_mono h.wire hw
      scores := fun j => (h.scores j).trans hs }

end SectionConjecture.LogBound.InternalSheets
