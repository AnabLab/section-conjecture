import SectionConjecture.LogBound.PriceChange.OrdinarySwitch
import SectionConjecture.LogBound.JointPlan.Centres.TerminalValues

/-!
# Logarithms at the three shutter points

Trwindow 316–352 and fxgrid 173–179. Start from the chosen analytic
determinations at the terminal arc, including its endpoint slots. Only
the shutter coordinate has to change to visit the previous two points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction TorusExpansion
open Schanuel MovingFlags Growth PriceChange ScalarSteps
open scoped Classical

variable {V : FI}

/-- The middle value at the given time, in the chosen embedding. -/
def middleValue (θ : ℂ) (Y : output V → ℂ) : ℂ := 1 + θ - spin (Y (.inr 0))

/-- Keep the arc logarithms on all stationary slots, using the specified
determination even at the last shutter value one. -/
def shutterLogs (θ : ℂ) (Y : output V → ℂ) : Option Bool → output V → ℂ
  | none => Function.update Y (.inr 4) (Complex.log 2 / tatePeriod)
  | some false => Function.update Y (.inr 4) (Complex.log (middleValue θ Y) / tatePeriod)
  | some true => Y

/-- Only the shutter changes along the whole pair of transports. -/
theorem shutterLogs_fixed (θ : ℂ) (Y : output V → ℂ) (s : Option Bool)
    (j : output V) (hj : j ≠ .inr 4) : shutterLogs θ Y s j = Y j := by
  rcases s with _ | (_ | _) <;> simp [shutterLogs, hj]

private theorem spin_log {z : ℂ} (hz : z ≠ 0) : spin (Complex.log z / tatePeriod) = z := by
  rw [spin, mul_div_cancel₀ _ tatePeriod_ne_zero, Complex.exp_log hz]

/-- At the shared point the exponentials recover every entry of the
marked tuple before the last shutter substitution. -/
theorem shutterLogs_start (θ : ℂ) {Y : output V → ℂ} {y : output V → ℂˣ}
    (hy : spin ∘ Y = fun j => (terminalValues true y j).val)
    (hw : (y (.inr 4)).val = 2) :
    spin ∘ shutterLogs θ Y none = fun j => (y j).val := by
  funext j
  rw [Function.comp_apply]
  by_cases h : j = .inr 4
  · subst j
    rw [shutterLogs, Function.update_self, spin_log two_ne_zero, hw]
  rw [shutterLogs_fixed _ _ _ _ h, ← Function.comp_apply (f := spin) (g := Y), hy]
  rcases j with i | i
  · rfl
  · have ne : i ≠ 4 := fun hi => h (congrArg Sum.inr hi)
    simp [terminalValues, ne]

/-- The nonzero middle value recovers the first shutter correction. -/
theorem shutterLogs_middle {θ : ℂ} {Y : output V → ℂ} (hm : middleValue θ Y ≠ 0) :
    spin (shutterLogs θ Y (some false) (.inr 4)) =
      1 + θ - spin (shutterLogs θ Y none (.inr 0)) := by
  rw [shutterLogs_fixed θ Y none _ (fun h => (by decide : (0 : Fin 6) ≠ 4) (Sum.inr.inj h)),
    shutterLogs, Function.update_self, spin_log hm]
  rfl

private theorem small_log {k : ℝ} (hk : 2 ≤ k) {z : ℂ}
    (lo : Real.exp (-(k ^ 2)) ≤ ‖z‖) (hi : ‖z‖ ≤ Real.exp (k ^ 2)) :
    ‖Complex.log z / tatePeriod‖ ≤ k ^ 4 := by
  have pos := (Real.exp_pos _).trans_le lo
  have h1 := Real.log_le_log (Real.exp_pos _) lo
  have h2 := Real.log_le_log pos hi
  rw [Real.log_exp] at h1 h2
  refine (Shape.norm_div_tau _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  rw [Complex.log_re, Complex.log_im]
  refine (add_le_add (abs_le.mpr ⟨h1, h2⟩) (Complex.abs_arg_le_pi _)).trans ?_
  have : 4 ≤ k ^ 2 := by nlinarith
  nlinarith [Real.pi_le_four, sq_nonneg (k ^ 2 - 4)]

/-- Use the terminal estimates at the first two shutter points as well.
Only the middle value needs a new bound away from zero. -/
theorem shutterLogs_budget {θ : ℂ} {k C : ℝ} {Y : output V → ℂ} {B : Band}
    (hk : 2 ≤ k) (hC : 1 ≤ C) (hCk : C ≤ k ^ 2)
    (height : ‖Y‖ ≤ k ^ 2 + 1)
    (slots : ∀ j, j ≠ .inr 2 → ‖spin (Y j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j))
    (lo : exp (-(k ^ 2)) ≤ ‖middleValue θ Y‖) (hi : ‖middleValue θ Y‖ ≤ exp C) :
    (∀ t j, ‖shutterLogs θ Y t j‖ ≤ k ^ 4) ∧
    (∀ t j, j ≠ .inr 2 → ‖spin (shutterLogs θ Y t j)‖ ≤
      exp (PhysicalTape.slotBudget V B k C true j)) := by
  have two : ‖(2 : ℂ)‖ ≤ exp C := by
    rw [Complex.norm_two]
    linarith only [hC, Real.add_one_le_exp C]
  have low : exp (-(k ^ 2)) ≤ ‖(2 : ℂ)‖ := by
    rw [Complex.norm_two]
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))).trans one_le_two
  have hm : middleValue θ Y ≠ 0 := norm_pos_iff.mp ((exp_pos _).trans_le lo)
  constructor
  · intro t j
    have old : ‖Y j‖ ≤ k ^ 4 := by
      refine (norm_le_pi_norm Y j).trans (height.trans ?_)
      have : 4 ≤ k ^ 2 := by nlinarith
      nlinarith [sq_nonneg (k ^ 2 - 4)]
    by_cases h : j = .inr 4
    · subst j
      rcases t with _ | (_ | _)
      · rw [shutterLogs, Function.update_self]
        exact small_log hk low (two.trans (exp_le_exp.mpr hCk))
      · rw [shutterLogs, Function.update_self]
        exact small_log hk lo (hi.trans (exp_le_exp.mpr hCk))
      · exact old
    rw [shutterLogs_fixed _ _ _ _ h]
    exact old
  · intro t j hj
    by_cases h : j = .inr 4
    · subst j
      rcases t with _ | (_ | _)
      · rw [shutterLogs, Function.update_self, spin_log two_ne_zero]
        exact two
      · rw [shutterLogs, Function.update_self, spin_log hm]
        exact hi
      · exact slots _ hj
    rw [shutterLogs_fixed _ _ _ _ h]
    exact slots _ hj

end SectionConjecture.LogBound.Coding.SmallColumns
