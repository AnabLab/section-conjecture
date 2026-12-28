import SectionConjecture.LogBound.JointPlan.Centres.ScalarAllowance
import SectionConjecture.LogBound.JointPlan.Centres.FlagCosts
import OAI.NumberTheory.Transcendence.Shared.TatePeriod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Logarithm determinations for the two scalar estimates

Fxgrid 174–179 and pocode 244–245. Prescribe the marked logarithms on
the endpoint slots and take principal logarithms on the remaining slots.
The list is fixed before choosing any lift. The same choice works for
the polynomial centering estimate and the exponential conversion estimate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open MarkedWires Filter

variable {S : Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {Bd : Scales.Band} {e s K C : ℝ} {k : ℕ}

/-- The four eventual inequalities used below are uniform in the lift.
In particular the fixed list contributes just one power of k. -/
theorem eventually_output_inputs {ι P : Type*} [TopologicalSpace P]
    {l : Filter ι} {n : ι → ℕ} (S : Shape) (C : ℝ) {W : Set P}
    {z : P → Fin h → ℂ} (hW : IsCompact W) (hz : ContinuousOn z W)
    (hn : Tendsto n l atTop) :
    ∀ᶠ i in l, 2 ≤ n i ∧ Fintype.card (ListIndex S) ≤ (n i) ^ 1 ∧
      C + Real.pi ≤ (n i : ℝ) ∧ ∀ x ∈ W, ∀ j, ‖z x j‖ ≤ (n i : ℝ) := by
  obtain ⟨T, hT⟩ := hW.exists_bound_of_continuousOn hz
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hn.eventually (eventually_ge_atTop 2),
      hn.eventually (eventually_ge_atTop (Fintype.card (ListIndex S))),
      hn'.eventually (eventually_ge_atTop (C + Real.pi)), hn'.eventually (eventually_ge_atTop T)]
      with i hk hN hC ht
  exact ⟨hk, by simpa only [pow_one] using hN, hC, fun x hx j =>
    (norm_le_pi_norm (z x) j).trans ((hT x hx).trans ht)⟩

private theorem norm_div_period_le (x : ℂ) : ‖x / tatePeriod‖ ≤ ‖x‖ := by
  rw [norm_div]
  apply div_le_self (norm_nonneg _)
  rw [tatePeriod, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  linarith [Real.pi_gt_three]

private theorem principal_log_le {y : ℂˣ} (hy : unitBound K y) :
    ‖Complex.log y.val‖ ≤ Real.log K + Real.pi := by
  have hp := norm_pos_iff.mpr y.ne_zero
  have hi : ‖y.val‖⁻¹ ≤ K := by
    rw [← norm_inv, ← Units.val_inv_eq_inv_val]
    exact hy.2
  have hl : |Real.log ‖y.val‖| ≤ Real.log K := by
    refine abs_le.mpr ⟨?_, Real.log_le_log hp hy.1⟩
    have h := Real.log_le_log (inv_pos.mpr hp) hi
    rw [Real.log_inv] at h
    exact neg_le.mp h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  exact add_le_add hl (Complex.abs_arg_le_pi _)

private theorem principal_log_square {y : ℂˣ} (hk : 2 ≤ k) (hadm : Bd.admits e s)
    (hC : C + Real.pi ≤ (k : ℝ)) (hy : unitBound K y)
    (hK : K ≤ Real.exp (C * (k : ℝ) ^ s)) :
    ‖Complex.log y.val‖ ≤ (k : ℝ) ^ 2 := by
  have hc := Bd.admitted_common hadm
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hx : 1 ≤ (k : ℝ) ^ s := Real.one_le_rpow hk₁ (by linarith [hc.floor])
  have hu : (k : ℝ) ^ s ≤ k := Real.rpow_le_self_of_one_le hk₁
    (hc.ceiling.1.trans (hc.ceiling.2.1.le.trans hc.ceiling.2.2.le))
  have hp : 0 < K := (norm_pos_iff.mpr y.ne_zero).trans_le hy.1
  have hlog : Real.log K ≤ C * (k : ℝ) ^ s :=
    (Real.log_le_log hp hK).trans_eq (Real.log_exp _)
  calc
    _ ≤ Real.log K + Real.pi := principal_log_le hy
    _ ≤ C * (k : ℝ) ^ s + Real.pi * (k : ℝ) ^ s :=
      add_le_add hlog (le_mul_of_one_le_right Real.pi_pos.le hx)
    _ = (C + Real.pi) * (k : ℝ) ^ s := (add_mul ..).symm
    _ ≤ (k : ℝ) * k := mul_le_mul hC hu (zero_le_one.trans hx) (Nat.cast_nonneg _)
    _ = (k : ℝ) ^ 2 := (sq _).symm

namespace HodgeData

variable (A : HodgeData S H) (y : A.outputVariables.α → ℂˣ) (z : Fin h → ℂ)

/-- The endpoint slots use the actual logarithms on the marked chart. -/
def chosenOutputLog (i : A.outputVariables.α) : ℂ :=
  Function.extend A.endpointSlot z (fun j => Complex.log (y j).val) i / tatePeriod

theorem chosenOutputLog_endpoint (j : Fin h) :
    tatePeriod * A.chosenOutputLog y z (A.endpointSlot j) = z j := by
  have hs : Function.Injective A.endpointSlot := by
    intro i j he
    exact Sum.inl.inj (A.jets.torusAndLie.injective (Sum.inl.inj (A.outputCoordinates.injective he)))
  rw [chosenOutputLog, hs.extend_apply, mul_comm, div_mul_cancel₀ _ tatePeriod_ne_zero]

theorem chosenOutputLog_exp (he : ∀ j, Complex.exp (z j) = (y (A.endpointSlot j)).val)
    (i : A.outputVariables.α) :
    Complex.exp (tatePeriod * A.chosenOutputLog y z i) = (y i).val := by
  by_cases hi : ∃ j, A.endpointSlot j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [chosenOutputLog_endpoint, he]
  · rw [chosenOutputLog, Function.extend_apply' _ _ _ hi, mul_comm,
      div_mul_cancel₀ _ tatePeriod_ne_zero, Complex.exp_log (y i).ne_zero]

/-- This is the output hypothesis of matched_power with l = 2. -/
theorem chosenOutputLog_square (hk : 2 ≤ k) (hadm : Bd.admits e s)
    (hC : C + Real.pi ≤ (k : ℝ)) (hz : ∀ j, ‖z j‖ ≤ (k : ℝ))
    (hy : ∀ t, unitBound K (y t)) (hK : K ≤ Real.exp (C * (k : ℝ) ^ s))
    (i : A.outputVariables.α) :
    ‖A.chosenOutputLog y z i‖ ≤ (k : ℝ) ^ 2 := by
  unfold chosenOutputLog
  refine (norm_div_period_le _).trans ?_
  by_cases hi : ∃ j, A.endpointSlot j = i
  · obtain ⟨j, rfl⟩ := hi
    have hs : Function.Injective A.endpointSlot := by
      intro i j he
      exact Sum.inl.inj (A.jets.torusAndLie.injective (Sum.inl.inj (A.outputCoordinates.injective he)))
    rw [hs.extend_apply]
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [sq]
    exact (hz j).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hk₁)
  · rw [Function.extend_apply' _ _ _ hi]
    exact principal_log_square hk hadm hC (hy i) hK

end HodgeData

namespace FactorialColumns

variable {A : HodgeData S H} {a : ℕ}

/-- No separate exponential bound on the chosen logarithms is needed.
Enlarge the unit budget to its maximum with the quadratic budget. -/
theorem chosen_torusAt_allowance (p : Location A false) (y : A.outputVariables.α → ℂˣ)
    (z : Fin h → ℂ) (u j : A.outputVariables.α)
    (ha : 0 < a) (hp : p.inputScale = A.scales a)
    (haK : (a : ℝ) ≤ K) (ht : unitBound K tatePeriodUnit) (hy : ∀ t, unitBound K (y t))
    (hj : 1 ≤ ‖(y j).val‖) (htime : ‖p.theta‖ ≤ K ∧ ‖p.theta⁻¹‖ ≤ K)
    (hk : 2 ≤ k) (hadm : Bd.admits e s) (hC : C + Real.pi ≤ (k : ℝ))
    (hz : ∀ j, ‖z j‖ ≤ (k : ℝ)) (hK : K ≤ Real.exp (C * (k : ℝ) ^ s)) :
    let E := torusAt p tatePeriodUnit y (A.chosenOutputLog y z) u j
    (∀ i, ‖E.output i‖ ≤ (k : ℝ) ^ 2) ∧
    ∃ B : ℝ, Conversion E B ∧
      B ≤ Real.exp (allowanceConstant A.outputVariables.α R (max C 4) * (k : ℝ) ^ s) := by
  have hL := A.chosenOutputLog_square y z hk hadm hC hz hy hK
  have hs : 1 / 2 ≤ s := by linarith [(Bd.admitted_common hadm).floor]
  have hsq : (k : ℝ) ^ 2 ≤ Real.exp (4 * (k : ℝ) ^ s) := by
    have h := FlagMatrix.pay_power (C := 0) hk hs 2
    norm_num at h
    exact h
  let K' := max K ((k : ℝ) ^ 2)
  have hle : K ≤ K' := le_max_left _ _
  have enlarge {x : ℂˣ} (hx : unitBound K x) : unitBound K' x :=
    ⟨hx.1.trans hle, hx.2.trans hle⟩
  have hprice : K' ≤ Real.exp (max C 4 * (k : ℝ) ^ s) :=
    max_le (hK.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
      (hsq.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
  exact ⟨hL, torusAt_allowance p tatePeriodUnit y (A.chosenOutputLog y z) u j ha hp
    (haK.trans hle) (enlarge ht) (fun i => enlarge (hy i)) hj
    ⟨htime.1.trans hle, htime.2.trans hle⟩ (fun i => (hL i).trans (le_max_right _ _))
    hk hs hprice⟩

end FactorialColumns
end SectionConjecture.LogBound.JointPlan.Centres
