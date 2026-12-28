import SectionConjecture.LogBound.SeedEstimates.ColdTurns
import SectionConjecture.LogBound.MarkedCharts.StableDepth
import SectionConjecture.LogBound.JointPlan.Centres.NominatedGraph

/-!
# One precision loss from the recursive cold frame to the adjusted lattice

The two returns may have different endpoints. Each has its own integral
turns at all vertices. Compare their root actions in the one fixed frame
of the cold plan and keep the original output route on the graph.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix Transport JointPlan.Centres JointPlan.Centres.Restriction

attribute [local instance] Clarity.holds

namespace DisplayColumns

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)

set_option maxHeartbeats 400000 in
/-- Every pair of recursive witnesses can use the same precision loss.
The extra depth depends only on the fixed change at the cold vertex. -/
theorem cold_turn_depth :
    ∃ c : ℕ, ∀ (l : ℕ) (u q u' q' : EmbeddingReturn E.1)
      (x y : ℤ → GL a.W.α ℤ_[2]) (i j : ℤ),
      a.cold.live.plan.IntegralTurns (fun _ => 1) u q x →
      a.cold.live.plan.IntegralTurns (fun _ => 1) u' q' y →
      GeneralLinearGroup.map (PadicInt.toZModPow (l + c)) (x i) =
        GeneralLinearGroup.map (PadicInt.toZModPow (l + c)) (y j) →
      GeneralLinearGroup.map (PadicInt.toZModPow l) (a.a.markedMatrix a.b q.x q.y q.route) =
        GeneralLinearGroup.map (PadicInt.toZModPow l)
          (a.a.markedMatrix a.b q'.x q'.y q'.route) := by
  obtain ⟨c, depth⟩ := MarkedCharts.LevelTorsors.stable_depth a.turnFrame
  exact ⟨c, fun l _ _ _ _ x y i j hx hy =>
    depth l (x i) (y j) _ _ (a.cold_turn_square hx i) (a.cold_turn_square hy j)⟩

set_option maxHeartbeats 400000 in
/-- Choose both actual turn sequences before the band or either splitting.
Agreement on the deeper level allows the second return's input to be
used with the first return's output in the joint digit graph. -/
theorem landing_turn_graph :
    ∃ c : ℕ, ∀ (u q u' q' : EmbeddingReturn E.1), u.y = q.y → u'.y = q'.y →
      ∃ x y : ℤ → GL a.W.α ℤ_[2],
        a.cold.live.plan.IntegralTurns (fun _ => 1) (atLanding u) q x ∧
        a.cold.live.plan.IntegralTurns (fun _ => 1) (atLanding u') q' y ∧
        ∀ (L : Region) (i j : ℤ),
          GeneralLinearGroup.map (PadicInt.toZModPow (L.len + c)) (x i) =
            GeneralLinearGroup.map (PadicInt.toZModPow (L.len + c)) (y j) →
          ∀ (l t : a.u.Basis) v w,
            t.readsAt L (opP L (a.a.markedMatrix a.b q'.x q'.y q'.route).val v)
              (opP L (a.a.output.trZ q.x q.y q.route).val w) ↔ l.readsAt L v w := by
  obtain ⟨c, depth⟩ := a.cold_turn_depth
  refine ⟨c, ?_⟩
  intro u q u' q' same same'
  obtain ⟨x, hx, _⟩ := a.integral_cold_turns u q same
  obtain ⟨y, hy, _⟩ := a.integral_cold_turns u' q' same'
  refine ⟨x, y, hx, hy, ?_⟩
  intro L i j agree l t v w
  have eq := depth L.len _ q _ q' x y i j hx hy agree
  have changeInput : opP L (a.a.markedMatrix a.b q'.x q'.y q'.route).val =
      opP L (a.a.markedMatrix a.b q.x q.y q.route).val :=
    congrArg (fun g : GL a.W.α (Word L) => op g.val) eq.symm
  rw [changeInput]
  exact a.a.band_graph a.b a.u l t a.hm a.allowed a.reads q.x q.y q.route L v w

end DisplayColumns

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
