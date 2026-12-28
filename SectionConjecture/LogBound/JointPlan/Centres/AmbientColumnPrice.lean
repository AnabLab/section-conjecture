import SectionConjecture.LogBound.JointPlan.Centres.PhysicalBlockFrame
import SectionConjecture.LogBound.JointPlan.Centres.AlignedLoss

/-!
# The price of the two comparisons before transfer

The moving frame bound and the coefficient in its displacement estimate
are fixed after the chart and the finite changes of paths have been chosen.
The scalar price is polynomial in the scale. Both comparisons use the same
displacement exponent, which may be chosen after the scale.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction Matrix Filter Scales
open scoped Alphabet

/-- The moving part at the two ends of a leg, after the same table
change has been applied at both ends. -/
def MovingColumns {ι : Type} [Fintype ι] [DecidableEq ι]
    (ideal physical : Tape ℂ ι) (δ K : ℝ) : Prop :=
  ∃ M N : BlockFrame ι, N.degree = M.degree ∧ M.tape = ideal ∧ N.tape = physical ∧
    M.Bounded K ∧ ∀ i j, ‖N.mat i j - M.mat i j‖ ≤ δ

/-- Keep the ordinary source and the two matrices internal. The issued
page needs only the two tapes in the column order of that page. -/
def PaidColumns {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (k x : ℝ)
    (ideal physical : Tape ℂ ι) : Prop :=
  ∃ (B A : Matrix ι ι ℂ) (source : Tape ℂ ι),
    ColumnComparison B A source ideal physical (Real.exp (-x / 2)) (k ^ n)

variable (D : Band) (h R N : ℕ)

private theorem eventually_split_price (K : ℝ) :
    ∀ᶠ k : ℝ in atTop, max K (splitScalarPrice h R N (k ^ 2)) ≤
      k ^ (1 + 4 * (2 * R - 1)) := by
  let L := max (Fintype.card (Low (Fin h) R)) N
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop K,
    eventually_ge_atTop ((L : ℝ) + 1)] with k hk hK hL
  have hk₁ : 1 ≤ k := by linarith only [hk]
  have hk₀ := zero_le_one.trans hk₁
  have hsq : 1 + k ^ 2 ≤ k ^ 3 := by
    linarith only [show (1 : ℝ) ≤ k ^ 2 from one_le_pow₀ hk₁, mul_le_mul_of_nonneg_right hk (sq_nonneg k)]
  have hp : ((L : ℝ) + 1) * (1 + k ^ 2) ≤ k ^ 4 := by
    refine (mul_le_mul hL hsq (by positivity) hk₀).trans_eq ?_
    ring
  apply max_le
  · exact hK.trans (le_self_pow₀ hk₁ (by omega))
  · rw [pow_add, pow_one, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp (2 * R - 1)).trans
      (le_mul_of_one_le_left (by positivity) hk₁)

/-- Convert the error of the dormant split basis to exactly the scalar
bound used for the aligned active matrix in `eventually_physical_frame`. -/
theorem eventually_split_error :
    ∀ᶠ k : ℝ in atTop, ∀ x : ℝ,
      splitScalarError h R N (2 * k ^ 2) (Real.exp (-x)) ≤
        Real.exp (-x + 2 * k ^ (D.α + 10 * D.upper + D.τ₁)) := by
  have hu : 0 < D.α + 10 * D.upper + D.τ₁ := by
    unfold Band.α Band.τ₁ Band.lower Band.upper
    linarith only [D.gamma.1, D.gamma.2]
  filter_upwards [eventual_centred_loss (max (Fintype.card (Low (Fin h) R)) N)
      (2 * R - 1) 0 0 hu] with k hk
  intro x
  simpa only [splitScalarError, splitScalarPrice, centredPrice, Nat.cast_zero,
    zero_mul, zero_add] using hk x

/-- A single threshold for all moving column pairs, on either branch.
The factor `C` may include the finite change of paths. -/
theorem eventually_pay_columns (C K : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ {x δ ε : ℝ}, k ≤ x → δ ≤ C * Real.exp (-x) →
    ε ≤ Real.exp (-x + 2 * k ^ (D.α + 10 * D.upper + D.τ₁)) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {B A : Matrix ι ι ℂ}
      {S F X : Tape ℂ ι},
    ColumnComparison B A S F X (max δ ε) (max K (splitScalarPrice h R N (k ^ 2))) →
    PaidColumns (1 + 4 * (2 * R - 1)) k x F X := by
  let u := D.α + 10 * D.upper + D.τ₁
  have hu : 0 < 1 - u := by
    unfold u Band.α Band.τ₁ Band.lower Band.upper
    linarith only [D.gamma.1]
  filter_upwards [eventually_split_price h R N K, eventually_gt_atTop 0,
      eventually_ge_atTop (2 * C), (tendsto_rpow_atTop hu).eventually_ge_atTop 4]
    with k hprice hk hC hg
  intro x δ ε hx hδ hε ι _ _ B A S F X comp
  have small : max δ ε ≤ Real.exp (-x / 2) := by
    apply max_le
    · have hc : C ≤ Real.exp (x / 2) :=
        (show C ≤ x / 2 + 1 by linarith only [hC, hx]).trans (Real.add_one_le_exp _)
      refine hδ.trans ((mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add]
      congr 1
      ring
    · have hu' : 4 * k ^ u ≤ k := by
        refine (mul_le_mul_of_nonneg_right hg (Real.rpow_pos_of_pos hk u).le).trans_eq ?_
        rw [← Real.rpow_add hk, sub_add_cancel, Real.rpow_one]
      exact hε.trans (Real.exp_le_exp.mpr (by unfold u at hu'; linarith only [hu', hx]))
  exact ⟨B, A, S, comp.unit, comp.first, comp.second,
    fun i j => (comp.diff i j).trans small, fun i j => (comp.inv i j).trans hprice⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
