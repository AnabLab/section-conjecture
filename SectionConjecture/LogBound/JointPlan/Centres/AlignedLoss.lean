import SectionConjecture.LogBound.JointPlan.Centres.AlignedScalar
import SectionConjecture.LogBound.JointPlan.Centres.CentredPriceLoss
import SectionConjecture.LogBound.Scales.Range

/-!
# Entry errors on the common centred scalar tape

The ideal logarithms need only the quadratic bound of the output
allowance. The enlarged estimate is uniform in the two locations and in
the displacement exponent. In particular, it can be used after choosing
a return and an order on either side of the retained pair.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction Matrix Filter Scales
open scoped Alphabet

variable (D : Band) (W I X O : FI) (h d R : ℕ)

local notation "L" => LongScalar (systems W h d R I X O)

set_option maxHeartbeats 400000 in
theorem eventually_aligned_error (M : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ {H : Ranks.Hodge h d R}
      {A : HodgeData (systems W h d R I X O).shape H}
      {arc arc' : Bool} {p : Location A arc} {p' : Location A arc'}
      (E : Extension p) (E' : Extension p') (j : Fin R) (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
      {x : ℝ}, 0 ≤ x → (∀ l, ‖E.output l‖ ≤ k ^ 2) →
      (∀ l, ‖E'.output l - E.output l‖ ≤ Real.exp (-x)) →
      (∀ a l, ‖centredScalarCorrection E' C (Pi.single a 1) l -
        centredScalarCorrection E (scalarCorrectionMap E j) (Pi.single a 1) l‖ ≤
          (max 1 M + 1) * Real.exp (-x + k ^ (D.α + 10 * D.upper + D.τ₁))) →
      ∀ l a, ‖alignedScalarMatrix E E' j C l a - (splitScalarFrame E).mat l a‖ ≤
        Real.exp (-x + 2 * k ^ (D.α + 10 * D.upper + D.τ₁)) := by
  have hu : 0 < D.α + 10 * D.upper + D.τ₁ := by
    unfold Band.α Band.τ₁ Band.lower Band.upper
    linarith only [D.gamma.1, D.gamma.2]
  filter_upwards [eventually_ge_atTop 1,
    eventual_centred_loss (max (Fintype.card (Low (Fin h) R)) (Fintype.card O.α))
      (2 * R - 1) (Fintype.card L) M hu] with k hk bound
  intro H A arc arc' p p' E E' j C x hx hy diff corr l a
  have he : Real.exp (-x) ≤ k ^ 2 :=
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)).trans (one_le_pow₀ hk)
  have old (u) : ‖E.output u‖ ≤ 2 * k ^ 2 := by linarith only [hy u, sq_nonneg k]
  have changed (u) : ‖E'.output u‖ ≤ 2 * k ^ 2 := by
    rw [← sub_add_cancel (E'.output u) (E.output u), two_mul]
    exact (norm_add_le _ _).trans (add_le_add ((diff u).trans he) (hy u))
  have hc : 0 ≤ (max 1 M + 1) * Real.exp (-x + k ^ (D.α + 10 * D.upper + D.τ₁)) :=
    mul_nonneg (add_nonneg (le_max_of_le_left zero_le_one) zero_le_one) (Real.exp_pos _).le
  exact (alignedScalarMatrix_entry_sub_le E E' j C (by positivity) (Real.exp_pos _).le
    hc old changed diff corr l a).trans (bound x)

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
