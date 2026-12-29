import SectionConjecture.LogBound.SeedEstimates.PassiveTurns
import SectionConjecture.LogBound.SeedEstimates.ColdEdge

/-!
# Keep the marked output fixed through all diagonal readings

Trmark 306–334. Only the diagonal argument varies. The child of
the last image is measured at each landing, while its turn-zero
transport and the marked output are taken at the expansion point.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix Transport Motion Grid DigitWindows

attribute [local instance] Clarity.holds

namespace DisplayColumns

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)

/-- Fix both the child turns and the marked output before choosing the
displacement. Keep every equation on the original finite label groups. -/
theorem coldEdge_at_all (q : EmbeddingReturn E.1) :
    ∃ x, (∀ u, s.plan.IntegralTurns (fun _ => 1) (atLanding u) q x) ∧
      ∀ (i : ℤ) (L : Region),
      let C := copZ L a.coldEdge.cleared.val
      C.comp (copP L (x i).val) =
        (copP L (a.a.markedMatrix a.b q.x q.y q.route).val).comp C := by
  obtain ⟨x, hx, eq⟩ := a.coldEdge_turns q q rfl
  exact ⟨x, fun u => hx.change_diagonal _ fun b hb =>
    aligned_at_diagonal (s.allowed b hb) u q, eq⟩

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
