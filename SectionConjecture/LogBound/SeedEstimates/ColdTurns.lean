import SectionConjecture.LogBound.SeedEstimates.PreparedColumns
import SectionConjecture.LogBound.SeedEstimates.LandingTurns

/-!
# Recursive turns at the cold root of the adjusted lattice

The root panel of the issued cold plan is the adjusted system itself.
The recursive basis is fixed by the plan. It intertwines the integral
turn at the root with the marked transport, and the right-normalized
turn is trivial there. No condition is imposed on the other vertices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix Transport Motion

attribute [local instance] Clarity.holds

namespace DisplayColumns

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)

/-- Change from the given cold coordinates to the frame chosen recursively
on the plan, using the original frames at all input occurrences. -/
def turnFrame : GL a.W.α ℚ_[2] :=
  Motion.frame (a.cold.live.plan.basis (fun _ => 1))

/-- The actual root move at a marked return is independent of the turn. -/
theorem cold_move (q : EmbeddingReturn E.1) (i : ℤ) :
    (a.cold.live.root.shot q).move i =
      liftTurn (a.a.markedMatrix a.b q.x q.y q.route) := by
  unfold liftTurn
  rw [a.a.cold_transport a.b a.cold]
  change (q.shot a.cold.target).move i = _
  rw [PointComparison.move, PointComparison.flow_zero _ _ rfl]
  exact _root_.one_mul _

set_option maxHeartbeats 400000 in
/-- Use the actual recursive turn, including the last quotient. The right
side is the same integral matrix used in the nominated digit graph. -/
theorem cold_turn_square {l q : EmbeddingReturn E.1} {x : ℤ → GL a.W.α ℤ_[2]}
    (hx : a.cold.live.plan.IntegralTurns (fun _ => 1) l q x) (i : ℤ) :
    liftTurn (x i) * a.turnFrame =
      a.turnFrame * liftTurn (a.a.markedMatrix a.b q.x q.y q.route) := by
  have e : liftTurn (x i) = Motion.read a.turnFrame ((a.cold.live.root.shot q).move i) :=
    (hx.shows (fun _ => 1) i).1
  rw [a.cold_move q i] at e
  rw [e, Motion.read, _root_.mul_assoc, _root_.inv_mul_cancel, _root_.mul_one]

set_option maxHeartbeats 400000 in
/-- Keep the entire witness of the recursive construction at the specified
landing. Only the root's normalized action is forced to be the identity. -/
theorem integral_cold_turns (u q : EmbeddingReturn E.1) (same : u.y = q.y) :
    ∃ x : ℤ → GL a.W.α ℤ_[2],
      a.cold.live.plan.IntegralTurns (fun _ => 1) (atLanding u) q x ∧
      ∀ i, liftTurn (x i) * a.turnFrame =
        a.turnFrame * liftTurn (a.a.markedMatrix a.b q.x q.y q.route) ∧
        x i * (x 0)⁻¹ = 1 := by
  have turns : ∃ x : ℤ → GL a.W.α ℤ_[2],
      a.cold.live.plan.IntegralTurns (fun _ => 1) (atLanding u) q x :=
    LivePlan.integral_landing (B := B) a.cold.live u q same
  obtain ⟨x, hx⟩ := turns
  refine ⟨x, hx, fun i => ⟨a.cold_turn_square hx i, ?_⟩⟩
  have e : x i = x 0 := by
    apply ArithmeticSystem.Integral.up_injective
    exact _root_.mul_right_cancel ((a.cold_turn_square hx i).trans (a.cold_turn_square hx 0).symm)
  rw [e]
  exact _root_.mul_inv_cancel (x 0)

end DisplayColumns

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
