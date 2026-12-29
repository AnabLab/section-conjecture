import SectionConjecture.LogBound.ScalarGates.Stored
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Delta

/-!
# Separate the fixed cost of scalar frames from the moving order
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith ScalarGates
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_wild rate_infinity)

variable {L K : Type} [Field K] [NumberField K]

/-- Separate the fixed frame and endpoint charge of a scalar moving gate from the charge
linear in its cutoff order. The latter keeps the pole and slope data of the gate. The bound
for the fixed part is independent of the order and of the coefficient field. The offset
formula in the premise is definitional for `rampBudget`, `constBudget` and `pertBudget`.
See trchoice 35–62 and 93–99 and addendum, Proposition 44. -/
theorem exists_moving_budget_split {e : L → ℕ+} (w : GrowthBudget K e)
    (N D : ℕ) [NeZero N] (A : Type) [Fintype A] (a b : L) (ka kb : ℤ)
    (hw : ∀ v σ, w.b v σ = unitCost v N A D (e a) (e b) ka kb)
    {g H : ℝ} (hD : 1 ≤ D) (hg : 0 ≤ g)
    (hmesh : 2 * (1 + Real.log (e a : ℕ)) + 2 * (1 + Real.log (e b : ℕ)) +
      Real.log 2 + 7 ≤ g * H) :
    ∃ fixed moving : GrowthBudget K e,
      w = fixed.merge moving ∧ fixed.m = 0 ∧ fixed.h = 0 ∧ moving.m = w.m ∧ moving.h = w.h ∧
      fixed.offset ≤
        2 * (Fintype.card (A × ZMod N) + 1) * (1 + Real.log N) +
        (2 * (Fintype.card A * Real.log (archConst N * (1 + N)) +
          Fintype.card (A × ZMod N) * Real.log N + Real.log N) +
          (|(N * ka : ℝ)| / (e a : ℕ) + |(N * kb : ℝ)| / (e b : ℕ))) ∧
      moving.offset ≤ g * ((D : ℝ) * H + Real.log (2 * (D : ℝ))) := by
  have hd : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hjet : 0 ≤ (D : ℝ) * Real.log 2 + 7 * D := by
    have := Real.log_nonneg one_le_two
    positivity
  have rfixed := rate_unitCost (N := N) K A 0 (e a) (e b) ka kb
  have rorder := (((rate_wild K (e a)).scale (show 0 ≤ 2 * (D : ℝ) by positivity)).add
    ((rate_wild K (e b)).scale (show 0 ≤ 2 * (D : ℝ) by positivity))).add
    ((rate_infinity K).scale hjet)
  let fixed : GrowthBudget K e :=
    { (0 : GrowthBudget K e) with
      b := fun v _ => unitCost v N A 0 (e a) (e b) ka kb
      b_nonneg := rfixed.nonneg
      b_summable := rfixed.summable }
  let moving : GrowthBudget K e :=
    { w with
      b := fun v _ => 2 * (D : ℝ) * wild v (e a) + 2 * (D : ℝ) * wild v (e b) +
        ((D : ℝ) * Real.log 2 + 7 * D) * infinity v
      b_nonneg := rorder.nonneg
      b_summable := rorder.summable }
  refine ⟨fixed, moving, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · apply GrowthBudget.ext
    · change w.m = 0 + w.m
      rw [zero_add]
    · funext v σ
      rw [hw v σ]
      change unitCost v N A D (e a) (e b) ka kb =
        unitCost v N A 0 (e a) (e b) ka kb +
          (2 * (D : ℝ) * wild v (e a) + 2 * (D : ℝ) * wild v (e b) +
            ((D : ℝ) * Real.log 2 + 7 * D) * infinity v)
      simp only [unitCost, Nat.cast_zero]
      ring
    · change w.h = 0 ⊔ w.h
      rw [sup_eq_right.mpr w.h_nonneg]
  · have hf : fixed.offset ≤ _ := rfixed.total
    simpa only [Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_one] using hf
  · have hrate : moving.offset ≤ _ := rorder.total
    have ho : moving.offset ≤
        (D : ℝ) * (2 * (1 + Real.log (e a : ℕ)) + 2 * (1 + Real.log (e b : ℕ)) +
          Real.log 2 + 7) := hrate.trans_eq (by ring)
    have hlog : 0 ≤ Real.log (2 * (D : ℝ)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two (by exact_mod_cast hD))
    have hm := mul_le_mul_of_nonneg_left hmesh hd
    have hnonneg := mul_nonneg hg hlog
    linarith only [ho, hm, hnonneg]

end
end SectionConjecture.LogBound.OperandCosts
