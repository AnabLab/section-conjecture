import SectionConjecture.LogBound.JointPlan.Centres.AmbientColumnPrice
import SectionConjecture.LogBound.SeedEstimates.AmbientFrameStability
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags

/-!
# Transfer the two physical column comparisons

The two ordinary common-source tapes can be different. The last
conclusion has the orientation and precision used by the issued page
at the original centre. No estimate for a pulled-back flag is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation hiding ht Maps
open JointPlan.Centres.WireSide

private theorem fixed_column_power (n : ℕ) :
    ∀ᵂ M, ∀ [Arith M] (k : ★ℝ), k ^ n = ☆(k ^ n) := by
  induction n with
  | zero =>
    eventually M =>
    intro _ k
    rw [pow_zero]
    transfer
    simp
  | succ n ih =>
    eventually M =>
    intro _ k
    rw [pow_succ, ‡ih k]
    transfer
    exact (pow_succ _ _).symm

set_option maxHeartbeats 400000 in
/-- The two bounds apply entrywise. In particular this also works for
an empty list, where there are no matrix entries to price. -/
theorem external_paid_columns (n : ℕ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type) [FrameIx I] [Fintype I] [DecidableEq I]
      {k C : ★ℝ} {c : ℕ}, Huge k → 2 * ((c + 3 : ℕ) : ★ℝ) ≤ C →
      ∀ (F X : iFlt ℂ I), ☆(PaidColumns n k (C * k) F X) →
      ∃ (A : Matrix I I (★ℂ)) (g : GL I (★ℂ)) (S : Tape (★ℂ) I),
        push A S = asFlt ℂ I X ∧ push g.val S = asFlt ℂ I F ∧
        MaxEntry (sharp k (c + 3)) (A - g.val) ∧
        MaxEntry (Subpower (sExp k)) g⁻¹.val := by
  eventually M =>
  intro _ _ I _ _ _ k C c hk depth F X h
  obtain ⟨B, A, S, cmp⟩ : ∃ (B A : iMat ℂ I I) (S : iFlt ℂ I),
      ☆(ColumnComparison B A S F X (Real.exp (-(C * k) / 2)) (k ^ n)) := by
    transfer [h]
    exact h
  have unit : IsUnit (asMat ℂ I I B) := by
    rw [‡(asMat_isUnit ℂ) I B]
    transfer [cmp]
    exact cmp.unit
  let g : GL I (★ℂ) := unit.unit
  have hg : g.val = asMat ℂ I I B := unit.unit_spec
  refine ⟨asMat ℂ I I A, g, asFlt ℂ I S, ?_, ?_, ?_, ?_⟩
  · rw [‡(asFlt_push ℂ) I I A S]
    congr 1
    transfer [cmp]
    exact cmp.second
  · rw [hg, ‡(asFlt_push ℂ) I I B S]
    congr 1
    transfer [cmp]
    exact cmp.first
  · intro i j
    change sharp k (c + 3) (cnorm ((asMat ℂ I I A - g.val) i j))
    apply (Displaced.sharp_cusp hk.nonneg depth).of_le
    rw [hg, Matrix.sub_apply, asMat_apply, asMat_apply]
    transfer [cmp]
    exact cmp.diff _ _
  · have hs : Subpower (sExp k) k := by
      simpa only [RealAPI.log_exp] using hk.exp.subpower_log
    have hp := hs.pow hk.nonneg n hk.exp
    rw [‡(fixed_column_power n) k] at hp
    intro i j
    change Subpower (sExp k) (cnorm (g⁻¹.val i j))
    apply hp.of_le
    rw [GeneralLinearGroup.coe_inv, hg, ‡(asMat_inv ℂ) I B, asMat_apply]
    transfer [cmp]
    exact cmp.inv _ _

set_option maxHeartbeats 400000 in
/-- Apply with `F = A.F 0` for the analytic frame of the issued page
and with its dormant tape `G`. The identifications on the left are with
the physical tapes, while the right-hand sides use the ideal display. -/
theorem ambient_of_paid_columns (n : ℕ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type) [FrameIx I] [Fintype I] [DecidableEq I]
      {k β C : ★ℝ} {a : ★Arena} {c : ℕ} (o : OrientationData k β a c),
      2 * ((c + 3 : ℕ) : ★ℝ) ≤ C →
      ∀ (F₀ G₀ X Y : iFlt ℂ I) (F G : Tape (★ℂ) I),
      ☆(PaidColumns n k (C * k) F₀ X) → ☆(PaidColumns n k (C * k) G₀ Y) →
      F = asFlt ℂ I X → G = asFlt ℂ I Y →
      NearFlags (sharp k (c + 3)) F (asFlt ℂ I F₀) ∧
      ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague k β ε) G (asFlt ℂ I G₀) := by
  eventually M =>
  intro _ _ I _ _ _ k β C a c o depth F₀ G₀ X Y F G act dorm hF hG
  obtain ⟨A, g, S, aX, aF, diffA, invA⟩ :=
    ‡(external_paid_columns n) I o.huge_k depth F₀ X act
  obtain ⟨B, h, T, bY, bG, diffB, invB⟩ :=
    ‡(external_paid_columns n) I o.huge_k depth G₀ Y dorm
  rw [hF, hG, ← aX, ← aF, ← bY, ← bG]
  exact (ambient_flags o diffA diffB invA invB S T).2.2

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
