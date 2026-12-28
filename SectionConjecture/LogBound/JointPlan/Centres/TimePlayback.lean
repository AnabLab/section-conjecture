import SectionConjecture.LogBound.JointPlan.Centres.PhysicalSlotJets
import SectionConjecture.LogBound.JointPlan.Centres.BoundedCorrection
import SectionConjecture.LogBound.Coding.BracketPair

/-!
# Univariate time polynomials in the ambient jet comparison

The constant and all positive powers of the time displacement have the
same coefficient bound. The price for multiplication by the ramp is
the same for the two time polynomials.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open Equations.Jet Coding Coding.OutputJets Coding.Components.Polynomials

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

namespace HodgeData

variable (A : HodgeData S H) (j : Fin R)

/-- The time displacement in the full output jet. -/
def timeDelta := Ambient.delta ℂ A.outputVariables.α (j.val + 1) (A.outputCoordinates (.inr ()))

/-- Evaluation at the time displacement kills every term above the jet order. -/
theorem includeJet_timePolynomial (P : Polynomial ℂ) :
    A.includeJet j (TimeJet.inJoint A.jets.pointVariables.α j.val
      (TimeJet.project j.val (P : PowerSeries ℂ))) = Polynomial.aeval (A.timeDelta j) P := by
  let Q := PowerSeries.trunc (j.val + 1) (P : PowerSeries ℂ)
  have hd : Polynomial.X ^ (j.val + 1) ∣ Q - P := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    dsimp only [Q]
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hi,
      Polynomial.coeff_coe, sub_self]
  obtain ⟨w, hw⟩ := hd
  rw [A.includeJet_timeSeries]
  change Polynomial.aeval (A.timeDelta j) Q = _
  apply sub_eq_zero.mp
  rw [← map_sub, hw, map_mul, map_pow, Polynomial.aeval_X, timeDelta, JetUnit.nil, zero_mul]

/-- The constant and positive time coefficients occupy disjoint slots. -/
theorem norm_timePolynomial {ε : ℝ} (hε : 0 ≤ ε) (P : Polynomial ℂ)
    (hP : ∀ l < j.val + 1, ‖P.coeff l‖ ≤ ε) :
    ‖jetCoeff _ _ (Polynomial.aeval (A.timeDelta j) P)‖ ≤ ε := by
  rw [← includeJet_timePolynomial]
  refine (A.norm_jetCoeff_includeJet_le j _).trans ?_
  let f := TimeJet.project j.val (P : PowerSeries ℂ)
  have hc (l : Fin (j.val + 1)) : ‖TimeJet.coeff j.val l f‖ ≤ ε := by
    change ‖PowerSeries.coeff l.val (P : PowerSeries ℂ)‖ ≤ ε
    rw [Polynomial.coeff_coe]
    exact hP l.val l.isLt
  change ‖(jetCoeff A.jets.pointVariables.α (j.val + 1) (TimeJet.coeff j.val 0 f • 1),
    fun l : Fin j.val => TimeJet.coeff j.val l.succ f)‖ ≤ _
  rw [Prod.norm_def, map_smul, norm_smul]
  exact max_le ((mul_le_of_le_one_right (norm_nonneg _) norm_jetCoeff_one_le).trans (hc 0))
    ((pi_norm_le_iff_of_nonneg hε).mpr fun l => hc l.succ)

/-- Multiplication by the ramp costs at most one summand per low monomial. -/
theorem ramp_time_dist {B ε η : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    {u : Ambient.Space ℂ A.outputVariables.α (j.val + 1)} (hu : JetBound B u)
    (cost : Fintype.card (Low A.outputVariables.α (j.val + 1)) * (B * ε) ≤ η)
    (P Q : Polynomial ℂ) (near : ∀ l < j.val + 1, ‖P.coeff l - Q.coeff l‖ ≤ ε) :
    JetBound η (u * (Polynomial.aeval (A.timeDelta j) P - Polynomial.aeval (A.timeDelta j) Q)) := by
  rw [← map_sub]
  apply jetBound_of_norm_le
  refine (norm_jetCoeff_mul_le _ _).trans (le_trans ?_ cost)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_jetCoeff_le_of_jetBound hB hu)
    (A.norm_timePolynomial j hε (P - Q) (fun l hl => by
      rw [Polynomial.coeff_sub]
      exact near l hl)) (norm_nonneg _) hB) (Nat.cast_nonneg _)

end HodgeData

namespace Location

variable {A : HodgeData S H} {side : Bool} (p : Location A side) (j : Fin R)

/-- The actual local series, including its constant coefficient. -/
def timeTrace (P : MvPolynomial A.jets.pointVariables.α ℂ) :=
  MvPolynomial.aeval
    (fun i => A.jets.displacement i + algebraMap ℂ (PowerSeries ℂ) (p.point i)) P

/-- The local chart polynomial through the specified jet order. -/
def timeTaylor (P : MvPolynomial A.jets.pointVariables.α ℂ) :=
  PowerSeries.trunc (j.val + 1) (p.timeTrace P)

/-- Substitute the actual arc before taking the time jet. -/
theorem timeCorrection_polynomial (P : MvPolynomial A.jets.pointVariables.α ℂ) :
    A.includeJet j ((A.jets.arc j).timeCorrection (JetArc.polynomialColumn p.point P)) =
      Polynomial.aeval (A.timeDelta j) (p.timeTaylor j P) := by
  have hd (i) : (A.jets.arc j).project (Ambient.delta ℂ _ (j.val + 1) i) =
      TimeJet.project j.val (A.jets.displacement i) := by
    change TimeJet.project j.val (MvPolynomial.aeval A.jets.displacement (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
  have sub : (A.jets.arc j).project (Ambient.taylor (j.val + 1) p.point P) =
      TimeJet.project j.val (p.timeTrace P) := by
    rw [Ambient.taylor, timeTrace, MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    simp only [Ambient.coord, map_add, hd, AlgHom.commutes]
  rw [JetArc.polynomialColumn, JetArc.timeCorrection_point, sub,
    A.includeJet_timeSeries]
  rfl

/-- Restrict a time power to the jet before inserting its coefficient. -/
theorem timeCorrection_power (r : ℕ) :
    A.includeJet j ((A.jets.arc j).timeCorrection
      (JetArc.timePower A.jets.pointVariables.α j.val p.theta r)) =
        Polynomial.aeval (A.timeDelta j) ((Polynomial.X + Polynomial.C p.theta) ^ r) := by
  rw [JetArc.timePower, JetArc.timeCorrection_time, ← A.includeJet_timePolynomial,
    Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]

/-- The scaled point monomial or the unchanged time power on the local arc. -/
def inputTaylor (l : S.inputs.α) : Polynomial ℂ :=
  Polynomial.C (p.inputScale l) * match A.jets.inputColumns l with
    | .inl m => p.timeTaylor j (MvPolynomial.monomial m.val 1)
    | .inr r => (Polynomial.X + Polynomial.C p.theta) ^ (r.val + 1)

/-- At the arc shutter the negative input is the full scaled time polynomial. -/
theorem negative_polynomial (hside : side = true) (l : S.inputs.α) :
    A.includeJet j (p.negative j l) = Polynomial.aeval (A.timeDelta j) (p.inputTaylor j l) := by
  have sm (c : ℂ) (u : Ambient.Joint A.jets.pointVariables.α j.val) :
      A.includeJet j (c • u) = algebraMap ℂ _ c * A.includeJet j u :=
    (map_smul (A.includeJetL j) c u).trans (Algebra.smul_def c (A.includeJetL j u))
  rw [negative, ite_eq_left hside, input, map_smul, sm, inputTaylor, map_mul, Polynomial.aeval_C]
  apply congrArg (fun z : Ambient.Space ℂ A.outputVariables.α (j.val + 1) =>
    algebraMap ℂ (Ambient.Space ℂ A.outputVariables.α (j.val + 1)) (p.inputScale l) * z)
  cases A.jets.inputColumns l with
  | inl m => exact p.timeCorrection_polynomial j _
  | inr r => exact p.timeCorrection_power j (r.val + 1)

end Location

namespace FactorialColumns

variable {F : Type} [Field F] [NumberField F] (e : F →ₐ[ℚ] ℂ)

/-- Translate after taking the prescribed truncation through degree N. -/
def translatedBracket (t : ℂ) (N : ℕ) (f : PowerSeries F) : Polynomial ℂ :=
  ((PowerSeries.trunc (N + 1) f).map e.toRingHom).comp (Polynomial.X + Polynomial.C t)

/-- A bracket reads the translated truncation at the time displacement. -/
theorem value_translatedBracket {V : FI} (z : output V → ℂ) (n N : ℕ) (f : PowerSeries F) :
    value e z n (Brackets.bracket V.α f N) =
      Polynomial.aeval (Ambient.delta ℂ (output V) n (.inr 0))
        (translatedBracket e (z (.inr 0)) N f) := by
  rw [Brackets.value_eq, translatedBracket, Polynomial.aeval_comp, map_add, Polynomial.aeval_X,
    Polynomial.aeval_C, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

end FactorialColumns
end SectionConjecture.LogBound.JointPlan.Centres
