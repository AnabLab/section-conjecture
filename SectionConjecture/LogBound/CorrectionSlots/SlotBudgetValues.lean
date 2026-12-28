import SectionConjecture.LogBound.CorrectionSlots.RampEnvelope
import SectionConjecture.LogBound.Coding.RampPrice

/-!
# Slot bounds for the two physical shutters

The shared columns pay for all the point coordinates. The added columns
omit those coordinates and keep the same bounds for time, basis and the
four auxiliary letters outside the ramp.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Filter Scales Coding Coding.OutputJets

variable {V : FI} {B : Band} {k C : ℝ} {D J : ℕ} {y : output V → ℂ} {side : Bool}

/-- The factorial slot alone fits the exponent used for the whole factorial germ. -/
theorem eventually_factorial_slot (B : Band) (R : ℕ) (hR : 0 < R) :
    ∀ᶠ k : ℝ in atTop, ((code B true R R k).H : ℝ) ≤ Real.exp (k ^ (5 * B.upper)) := by
  filter_upwards [code.factorial_price B true R R] with k hf
  let J := (code B true R R k).H
  have hfac : 1 ≤ (R.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos R
  calc
    (J : ℝ) ≤ 1 + (J : ℝ) := le_add_of_nonneg_left zero_le_one
    _ ≤ (1 + (J : ℝ)) ^ R :=
      le_self_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hR.ne'
    _ ≤ (R.factorial : ℝ) * (1 + (J : ℝ)) ^ R :=
      le_mul_of_one_le_left (by positivity) hfac
    _ ≤ Real.exp (k ^ (5 * B.upper)) := hf

/-- Both shutter settings fit the same budget away from the ramp.
The second estimate is restricted to the slots used by the added columns. -/
theorem slotBudget_values (base : Base D J y) (hC : 1 ≤ C)
    (hw : y (.inr 4) = if side then 1 else 2)
    (ht : ‖y (.inr 0)‖ ≤ Real.exp C) (hb : ‖y (.inl (.inr ()))‖ ≤ Real.exp C)
    (hp : ∀ i, ‖y (.inl (.inl i))‖ ≤ Real.exp (C * k ^ (B.α + 10 * B.upper)))
    (hJ : (J : ℝ) ≤ Real.exp (k ^ (5 * B.upper))) :
    (∀ j : output V, j ≠ .inr 2 → ‖y j‖ ≤ Real.exp (slotBudget V B k C true j)) ∧
    (∀ j : output V, j ≠ .inr 2 → (∀ i, j ≠ .inl (.inl i)) →
      ‖y j‖ ≤ Real.exp (slotBudget V B k C false j)) := by
  have htwo : (2 : ℝ) ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  have aux (fixed : Bool) (i : Fin 6) (hi : i ≠ 2) :
      ‖y (.inr i)‖ ≤ Real.exp (slotBudget V B k C fixed (.inr i)) := by
    fin_cases i
    · exact ht
    · change ‖y (.inr 1)‖ ≤ Real.exp C
      rw [base.binary, Complex.norm_two]
      exact htwo
    · exact (hi rfl).elim
    · have hD : 0 < D := Nat.pos_of_ne_zero (by
        intro he
        have hd := base.denominator
        rw [he, Nat.cast_zero, zero_mul] at hd
        exact zero_ne_one hd)
      change ‖y (.inr 3)‖ ≤ Real.exp 0
      rw [eq_inv_of_mul_eq_one_right base.denominator, norm_inv, Complex.norm_natCast,
        Real.exp_zero]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hD)
    · change ‖y (.inr 4)‖ ≤ Real.exp C
      rw [hw]
      split
      · rw [norm_one]
        exact (by norm_num : (1 : ℝ) ≤ 2).trans htwo
      · rw [Complex.norm_two]
        exact htwo
    · change ‖y (.inr 5)‖ ≤ Real.exp (k ^ (5 * B.upper))
      rw [base.factorial, Complex.norm_natCast]
      exact hJ
  constructor
  · rintro ((i | ⟨⟩) | i) hn
    · exact hp i
    · exact hb
    · exact aux true i (fun h => hn (congrArg Sum.inr h))
  · rintro ((i | ⟨⟩) | i) hn hpoint
    · exact (hpoint i rfl).elim
    · exact hb
    · exact aux false i (fun h => hn (congrArg Sum.inr h))

end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
