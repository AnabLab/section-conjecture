import SectionConjecture.LogBound.JointPlan.Centres.OutputLogBounds
import SectionConjecture.LogBound.JointPlan.Centres.Minors

/-!
# The actual output slots of the finite digit identity

Use the ordinary test for every point coordinate. The encoder fixes
the binary, inverse denominator and factorial slots. The remaining
coordinates are the algebraic basis, time, ramp and shutter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups Coding

variable {V : FI} {L ι : Type} [Field L]
    {x : V.α → L} {f : ι → MvPolynomial V.α L} {σ : L →+* ℂ}
    {k R D J : ℕ} {Bd : Scales.Band} {e s K : ℝ}

private theorem unitBound_of_norm {z : ℂˣ} (h : 1 ≤ ‖z.val‖) (hu : ‖z.val‖ ≤ K) :
    unitBound K z := by
  refine ⟨hu, ?_⟩
  rw [Units.val_inv_eq_inv_val, norm_inv]
  exact (inv_le_one_of_one_le₀ h).trans (h.trans hu)

/-- The selected embedding controls both directions for every ordinary
point slot, including the Lie slots. Nonvanishing follows from the match. -/
theorem OrdinaryAt.unit_of_slot {σ' : Type} {x' : σ' → L} {f' : ι → MvPolynomial σ' L}
    (h : OrdinaryAt Bd (k : ℝ) R x' f' σ) (hk : 2 ≤ k) (hadm : Bd.admits e s)
    (hK : Real.exp ((k : ℝ) ^ s) ≤ K) (i : σ') (y : ℂˣ) (hy : y.val = σ (x' i)) :
    unitBound K y := by
  have hn : x' i ≠ 0 := fun hi => y.ne_zero (by rw [hy, hi, map_zero])
  have hu : Real.exp ((k : ℝ) ^ (Bd.α + 10 * Bd.upper)) ≤ K :=
    (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
      (Bd.admitted_common hadm).height.le)).trans hK
  obtain ⟨h₁, h₂⟩ := h.coordinates i hn
  unfold unitBound
  rw [Units.val_inv_eq_inv_val, hy]
  exact ⟨h₁.trans hu, h₂.trans hu⟩

set_option maxHeartbeats 400000 in
/-- Verify all the coordinate and factorial hypotheses of
chosen_torusAt_allowance on the enlarged output register. -/
theorem factorial_output_slots (y : OutputJets.output V → ℂˣ)
    (base : OutputJets.Base D J (fun i => (y i).val))
    (h : OrdinaryAt Bd (k : ℝ) R x f σ) (hk : 2 ≤ k) (hadm : Bd.admits e s)
    (hK : Real.exp ((k : ℝ) ^ s) ≤ K)
    (points : ∀ i, (y (.inl (.inl i))).val = σ (x i))
    (hD : (D : ℝ) ≤ K) (hJ : (J : ℝ) ≤ K)
    (basis : unitBound K (y (.inl (.inr ())))) (time : unitBound K (y (.inr 0)))
    (ramp : unitBound K (y (.inr 2))) (shutter : unitBound K (y (.inr 4))) :
    (∀ i, unitBound K (y i)) ∧ 1 ≤ ‖(y (.inr 5)).val‖ := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hx : 1 ≤ (k : ℝ) ^ s :=
    Real.one_le_rpow hk₁ (by linarith [(Bd.admitted_common hadm).floor])
  have htwo : 2 ≤ K := by linarith [Real.add_one_le_exp ((k : ℝ) ^ s)]
  have hb : (y (.inr 1)).val = 2 := base.binary
  have hd : (D : ℂ) * (y (.inr 3)).val = 1 := base.denominator
  have hj : (y (.inr 5)).val = J := base.factorial
  have hf : 1 ≤ ‖(y (.inr 5)).val‖ := by
    rw [hj, Complex.norm_natCast]
    exact_mod_cast base.positive
  refine ⟨?_, hf⟩
  rintro ((i | ⟨⟩) | i)
  · exact h.unit_of_slot hk hadm hK i _ (points i)
  · exact basis
  · fin_cases i
    · exact time
    · change unitBound K (y (.inr 1))
      exact unitBound_of_norm (by rw [hb, Complex.norm_two]; norm_num)
        (by rw [hb, Complex.norm_two]; exact htwo)
    · exact ramp
    · have hp : 0 < D := Nat.pos_of_ne_zero (by
        intro he
        rw [he, Nat.cast_zero, zero_mul] at hd
        exact zero_ne_one hd)
      have hp' : (1 : ℝ) ≤ D := by exact_mod_cast hp
      change unitBound K (y (.inr 3))
      unfold unitBound
      rw [Units.val_inv_eq_inv_val, eq_inv_of_mul_eq_one_right hd, inv_inv, norm_inv,
        Complex.norm_natCast]
      exact ⟨(inv_le_one_of_one_le₀ hp').trans (hp'.trans hD), hD⟩
    · exact shutter
    · change unitBound K (y (.inr 5))
      apply unitBound_of_norm hf
      rw [hj, Complex.norm_natCast]
      exact hJ

end SectionConjecture.LogBound.JointPlan.Centres
