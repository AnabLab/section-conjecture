import SectionConjecture.LogBound.JointPlan.Centres.ChosenFactorial
import SectionConjecture.LogBound.JointPlan.Centres.LogTaylorColumns

/-!
# Physical factorial coordinates at either location

The sampled location supplies every point input and the time. The
embedded basis, ramp, denominator, shutter and factorial retain the
values used by the common code. At the common location the definition
reduces to `chosenValues`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Scales Coding PriceBounds MovingGates.Radial

variable (B : Band) (q : Nat.Primes) (m k : ℕ)
    {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {arc : Bool}

section

variable {A : HodgeData S H} (p : Location A arc) (hx : ∀ i, p.point i ≠ 0) (b u : ℂˣ)

def sampledValues : OutputJets.output A.jets.pointVariables → ℂˣ :=
  commonValues (V := A.jets.pointVariables)
    (D := multiplier q ⌊ramp B k⌋₊ ^ m) (J := (code B true R R k).H)
    (fun i => Units.mk0 (p.point i) (hx i)) b (Units.mk0 p.theta p.theta_ne) u
    (pow_pos (multiplier_pos ..) _) (pow_pos (Nat.factorial_pos _) _)

theorem sampledValues_base :
    OutputJets.Base (multiplier q ⌊ramp B k⌋₊ ^ m) (code B true R R k).H
      (fun i => (sampledValues B q m k p hx b u i).val) :=
  commonValues_base (V := A.jets.pointVariables)
    (D := multiplier q ⌊ramp B k⌋₊ ^ m) (J := (code B true R R k).H)
    (fun i => Units.mk0 (p.point i) (hx i)) b (Units.mk0 p.theta p.theta_ne) u
    (pow_pos (multiplier_pos ..) _) (pow_pos (Nat.factorial_pos _) _)

end

/-- Slot identities for the endpoint, logarithmic Taylor columns and
the ramp in the two physical error estimates. -/
theorem sampledValues_points (T W : FI) (a : HodgeData S H)
    (ι : a.jets.equationGenerators.α ↪ T.α) (p : Location (onColumns T W a ι) arc)
    (hx : ∀ i, p.point i ≠ 0) (b u : ℂˣ) :
    let A := onColumns T W a ι
    let y := sampledValues B q m k p hx b u
    pointValues A y = p.point ∧
    (∀ j, (y (A.endpointSlot j)).val = p.point (A.jets.torusAndLie (.inl j))) ∧
    (y (A.outputCoordinates (.inr ()))).val = p.theta ∧
    y (.inr 2) = u ∧ (y (.inr 5)).val = ((code B true R R k).H : ℂ) := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/-- Forward and reciprocal estimates for a positive integer slot. -/
private theorem integer_slot {K : ℝ} (n : ℕ) (hn : 0 < n) (hK : (n : ℝ) ≤ K) (w : ℂˣ)
    (hw : w.val = (n : ℂ)) : unitBound K w := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold unitBound
  rw [Units.val_inv_eq_inv_val, hw, norm_inv, Complex.norm_natCast]
  exact ⟨hK, (inv_le_one_of_one_le₀ h).trans (h.trans hK)⟩

set_option maxHeartbeats 400000 in
/-- All nonconstant inputs are bounded in their own coordinates.
No ordinary minor test is required at the sampled location. -/
theorem sampledValues_bound {A : HodgeData S H} (p : Location A arc)
    (hx : ∀ i, p.point i ≠ 0) (b u : ℂˣ) {K : ℝ} (two : 2 ≤ K)
    (hD : ((multiplier q ⌊ramp B k⌋₊ ^ m : ℕ) : ℝ) ≤ K)
    (hJ : ((code B true R R k).H : ℝ) ≤ K)
    (hb : unitBound K b) (hu : unitBound K u)
    (ht : ‖p.theta‖ ≤ K ∧ ‖p.theta⁻¹‖ ≤ K)
    (hp : ∀ i, ‖p.point i‖ ≤ K ∧ ‖(p.point i)⁻¹‖ ≤ K) :
    ∀ i, unitBound K (sampledValues B q m k p hx b u i) := by
  let y := sampledValues B q m k p hx b u
  have htwo : (2 : ℕ) > 0 := by decide
  have htwo' : ((2 : ℕ) : ℝ) ≤ K := by simpa using two
  have base := sampledValues_base B q m k p hx b u
  rintro ((i | ⟨⟩) | i)
  · rw [unitBound, Units.val_inv_eq_inv_val]
    exact hp i
  · exact hb
  · fin_cases i
    · rw [unitBound, Units.val_inv_eq_inv_val]
      exact ht
    · exact integer_slot 2 htwo htwo' (y (.inr 1)) (by
        change (2 : ℂ) = ((2 : ℕ) : ℂ)
        norm_num)
    · exact hu
    · change unitBound K (y (.inr 3))
      have prod : ((multiplier q ⌊ramp B k⌋₊ ^ m : ℕ) : ℂ) * (y (.inr 3)).val = 1 :=
        base.denominator
      have hd : ((y (.inr 3))⁻¹).val = ((multiplier q ⌊ramp B k⌋₊ ^ m : ℕ) : ℂ) := by
        rw [Units.val_inv_eq_inv_val, eq_inv_of_mul_eq_one_right prod, inv_inv]
      have inv := integer_slot _ (pow_pos (multiplier_pos ..) _) hD (y (.inr 3))⁻¹ hd
      rw [unitBound, inv_inv, and_comm] at inv
      exact inv
    · exact integer_slot 2 htwo htwo' (y (.inr 4)) (by
        change (2 : ℂ) = ((2 : ℕ) : ℂ)
        norm_num)
    · exact integer_slot _ (pow_pos (Nat.factorial_pos _) _) hJ (y (.inr 5)) base.factorial

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
