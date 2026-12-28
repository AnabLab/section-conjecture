import SectionConjecture.LogBound.SeedEstimates.PreparedColumns
import SectionConjecture.LogBound.SeedEstimates.MovingStep
import SectionConjecture.LogBound.JointPlan.Centres.IntegralExact
import SectionConjecture.LogBound.JointPlan.Centres.MovingOutput
import SectionConjecture.LogBound.JointPlan.Centres.ListMarkers

/-!
# The two moving readings on the prepared lattice

For #2720. Use a single integral splitting for the active and dormant
flags. Undo the window change in both tapes and apply the central read
on the cold vertex. The common factor from the lattice adjustment and
clearing disappears inside each complex flag step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres FlagInterpolation

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {H : Hall} {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {r : Pass D.1 H}
    {p : CentralPlan ok D ((PeriodFlags.jetSum (R := R) U V).pull r) F s}
    {j : ℕ} (a : PreparedJet p j) (b : a.u.Basis)

namespace PreparedJet

set_option maxHeartbeats 400000 in
/-- Read the two output summands jointly on a single complex flag. -/
theorem moving_read {A : Tape ℂ a.W.α} {T : Tape ℂ (PeriodFlags.Ix h d R)}
    (carry : p.read.Carries
      (push ((a.a.rationalColumns a.b).map (algebraMap ℚ ℂ)) A) T)
    (t : ℤ) (P' : Request h d → ℂ) (D' : Coeff h d R → ℂ) :
    (∃ z, b.movingVector z P' D' ∈ A t) ↔ Sum.elim P' D' ∈ T t := by
  let μ := (a.a.clear.d : ℚ)⁻¹ * (a.m : ℚ)
  have hμ : (μ : ℂ) ≠ 0 := by
    have hd : (a.a.clear.d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr a.a.clear.ne
    have hm : (a.m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.hm.ne'
    exact_mod_cast (show μ ≠ 0 from mul_ne_zero (inv_ne_zero hd) hm)
  exact p.read.moving_step (a.a.rationalColumns a.b) (b.moving.map (Int.cast : ℤ → ℂ))
    μ hμ (integral_exact (p.read.test * a.a.rationalColumns a.b) b.moving (a.test_columns b) ℂ)
    (moving_output (p.read.out * a.a.rationalColumns a.b) b.moving μ (a.out_columns b))
    carry t (Sum.elim P' D')

set_option maxHeartbeats 400000 in
/-- On an actual window these are the central flags of the original
jet panel at the prescribed Betti marking. The same forgotten block is
used for both readings, with independent existential coordinates. -/
theorem window_readings {ι : Type} [Finite ι]
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (w : (a.cold.live.table π onto).Window a.cold.live.plan) (src : w.SourceGoal)
    {I X O : FI} (z : EmbeddingReturn D.1) (M : WireSide.Matrices a.W I X O h d R)
    (hm : w.Source z M) (blocks : WireSide.RawBlocks M)
    (t : ℤ) (P' : Request h d → ℂ) (D' : Coeff h d R → ℂ) :
    let Y := (PeriodFlags.jetSum (R := R) U V).pull r
    ((∃ u, b.movingVector u P' D' ∈ push (w.b⁻¹).val blocks.activeMoving t) ↔
      Sum.elim P' D' ∈ push (Y.P z.y).val (p.evaluate (D.1.eval z.y)) t) ∧
    ((∃ u, b.movingVector u P' D' ∈ push (w.b⁻¹).val blocks.dormantMoving t) ↔
      Sum.elim P' D' ∈ quiescent (z.shot Y).H t) := by
  intro Y
  obtain ⟨active, dormant⟩ := a.cold.at_window π onto w src z M hm blocks
  exact ⟨a.moving_read b active t P' D', a.moving_read b dormant t P' D'⟩

end PreparedJet
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
