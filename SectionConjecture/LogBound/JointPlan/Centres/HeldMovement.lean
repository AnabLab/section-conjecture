import SectionConjecture.LogBound.JointPlan.Centres.AmbientColumnPrice

/-!
# Moving columns on the retained physical segment

Translate the common error bound into the one-power inverse bound used
on the grid. The two frames may have different degrees from each other.
Each keeps its own degree along the segment.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds FlagInterpolation Filter

/-- On the moving summand the bounded inverse costs only one power.
Neither bound requires the index type to be nonempty. -/
theorem eventually_paid_moving (C K : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ {x δ : ℝ}, k ≤ x → δ ≤ C * Real.exp (-x) →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {F X : Tape ℂ ι},
      MovingColumns F X δ K → PaidColumns 1 k x F X := by
  filter_upwards [eventually_ge_atTop (2 * C), eventually_ge_atTop K] with k hC hK
  rintro x δ hx hδ ι _ _ F X ⟨M, N, deg, rfl, rfl, bound, diff⟩
  have small : δ ≤ Real.exp (-x / 2) := by
    have hc : C ≤ Real.exp (x / 2) :=
      (show C ≤ x / 2 + 1 by linarith only [hC, hx]).trans (Real.add_one_le_exp _)
    refine hδ.trans ((mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨M.mat, N.mat, std M.degree, M.unit, rfl, ?_,
    fun i j => (diff i j).trans small, fun i j => (bound i j).2.trans ?_⟩
  · exact congrArg (fun d => push N.mat (std d)) deg.symm
  · simpa only [pow_one] using hK

/-- Both moving tapes come from the same short segment. Keep its error
after evaluating the full ambient columns. -/
def HeldMovement {ι : Type} [Fintype ι] [DecidableEq ι] (C K x : ℝ)
    (P Q U V : Tape ℂ ι) : Prop :=
  ∃ δ : ℝ, δ ≤ C * Real.exp (-x) ∧ MovingColumns P U δ K ∧ MovingColumns Q V δ K

theorem HeldMovement.eventually_paid (C K : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ {x : ℝ}, k ≤ x →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P Q U V : Tape ℂ ι},
      HeldMovement C K x P Q U V → PaidColumns 1 k x P U ∧ PaidColumns 1 k x Q V := by
  filter_upwards [eventually_paid_moving C K] with k paid
  rintro x hx ι _ _ P Q U V ⟨δ, hδ, left, right⟩
  exact ⟨paid hx hδ left, paid hx hδ right⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
