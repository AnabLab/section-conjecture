import SectionConjecture.LogBound.SeedEstimates.TurnFrames
import SectionConjecture.LogBound.SeedEstimates.LeafTurns
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.RequestSamples
import SectionConjecture.LogBound.SeedEstimates.LandingReturn

/-!
# From an actual return to the turns at every node

The two arguments are the occupied return and its prescribed reference
at the same point of the universal cover. Keep the point through every
refinement. At a pair use the diagonal return for both tensor factors.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

namespace Motion

variable {P I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {U : P → PointComparison I} {V : P → PointComparison J} {l q : P}

theorem Aligned.dual (u : Aligned U l q) :
    Aligned (fun p => (U p).dual) l q := by
  intro n
  simp only [PointComparison.move_dual, u n, ratio, ← map_inv, ← _root_.map_mul]

theorem Aligned.tensor (u : Aligned U l q) (v : Aligned V l q) :
    Aligned (fun p => (U p).tensor (V p)) l q := by
  intro n
  simp only [PointComparison.move_tensor, u n, v n, ratio, ← map_inv, ← _root_.map_mul]
  rfl

end Motion

namespace Ordinary
open Motion

variable {K : IntermediateField ℚ ℂ} {D : Desk K → Prop} {d E : Subtype D}
    [Tangent.Current] {N : Generators d} {B : Tests N}

theorem PairRequest.aligned (r : PairRequest B E) (q : EmbeddingReturn E.1) :
    Aligned r.input.shot (atLanding q) q := by
  have e : Aligned (fun p => r.Y.shot (r.mark p)) (atLanding q) q := by
    intro n
    dsimp only [ratio]
    rw [r.mark_landing]
    exact (atLanding_move r.Y (r.mark q) (r.mark q) n).2
  rw [r.input_eq]
  exact e.tensor e.dual

theorem aligned_of_admissible {s : Input E.1.A (EmbeddingReturn E.1)}
    (h : admissible d B.selection E s) (q : EmbeddingReturn E.1) :
    Aligned s.shot (atLanding q) q := by
  obtain ⟨t⟩ := h
  refine t.foldAt (fun a => Aligned a.shot (atLanding q) q) ?_ ?_
    (fun _ u => u.dual) (fun _ _ u v => u.tensor v) .nil
  · intro _ _ _ _ _ _ _ _ _ r _ regular chosen chain
    let a : PairRequest B E := ⟨_, _, _, _, _, _, _, _, r, regular, Classical.choice chosen, chain⟩
    exact a.aligned q
  · intro n
    change PointComparison.unit.move n = PointComparison.unit.move n * (PointComparison.unit.move 0)⁻¹
    rw [PointComparison.move_unit 0, inv_one, _root_.mul_one]

/-- Use exactly the chosen landing on the universal cover. -/
theorem LivePlan.issuedMoves (s : LivePlan (admissible d B.selection) E)
    (p q : EmbeddingReturn E.1) (same : p.y = q.y) :
    ∀ g, s.plan.IssuedMoves (atLanding p) q g := by
  have e : atLanding p = atLanding q := by simp only [atLanding, same]
  rw [e]
  apply Plan.issuedMoves_of_inputs
  exact fun a ha => aligned_of_admissible (s.allowed a ha) q

/-- Every return gives integral turns at all nodes, with both the raw
and the normalized squares at every level. The frame at each input
is its original one. The landing is the prescribed universal lift. -/
theorem LivePlan.integral_landing (s : LivePlan (admissible d B.selection) E)
    (p q : EmbeddingReturn E.1) (same : p.y = q.y) :
    ∃ x, s.plan.IntegralTurns (fun _ => 1) (atLanding p) q x := by
  have e : atLanding p = atLanding q := by simp only [atLanding, same]
  rw [e]
  apply Plan.integral_turns
  · exact fun a ha => aligned_of_admissible (s.allowed a ha) q
  · intro a ha n
    obtain ⟨x, hx⟩ := s.original_turns q a ha n
    refine ⟨x, ?_⟩
    simpa only [frame, liftTurn, Motion.read, _root_.map_one, inv_one, _root_.one_mul, _root_.mul_one]
      using hx

end Ordinary
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
