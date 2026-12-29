import SectionConjecture.LogBound.SeedEstimates.PlanArrowReading

/-!
# The terminal arrow in the displayed coordinates

Trmark 340–378. Use the integral turns of the child at the
expansion point and the marked matrix in the displayed lattice.
Only the diagonal argument changes with the displaced grading.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows Transport

universe v w

namespace DisplayColumns
attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)

/-- Read the original page with its last cold register. The turn on
the display is the marked matrix of this same arithmetic return. -/
theorem display_reading :
    a.cold.plan.readsIn.{v,w} 1
      (fun L {_} data node leaf =>
        (s.plan.integralGraph L data node leaf).row (C := Band.regionWire L a.W)
          (copZ L a.coldEdge.cleared.val))
      (fun l q u => u 0 = a.a.markedMatrix a.b q.x q.y q.route ∧
        ∃ x, s.plan.IntegralTurns (fun _ => 1) l q x) := by
  refine Plan.reading_image (f := a.cold.arrow) (ag := a.cold.agrees) (epi := a.cold.onto)
    (B := s.root.shot) (C := fun z => z.shot a.cold.target) s.plan.reading 1
    (fun l q u => u 0 = a.a.markedMatrix a.b q.x q.y q.route ∧
      ∃ x, s.plan.IntegralTurns (fun _ => 1) l q x) ?_
  rintro l q u ⟨hu, x⟩
  refine ⟨?_, x⟩
  rw [hu, ← a.cold_move q 0]
  change (q.shot a.cold.target).move 0 = _
  simp [Motion.frame, Motion.read]

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
