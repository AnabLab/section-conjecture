import SectionConjecture.LogBound.SeedEstimates.DeskArrows
import SectionConjecture.LogBound.SeedEstimates.ColdEdge

/-!
# Arithmetic endpoints of the last arrow at the adjusted output

Trmark 299–318 and 372–378. At the last vertex use the marked lattice
of the arithmetic display itself. The source uses the given live plan,
with the chosen splittings down to the original input lattices.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix Transport Motion Grid DigitWindows

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E}

/-- Use all the actual requested pairs on the final refinement. -/
def LivePlan.sourceVertex (s : LivePlan (admissible d₀ B.selection) E) :
    IntegralVertex s.root.shot (s.plan.basis (fun _ => 1)) :=
  s.plan.integralVertex (fun a ha => onDesk_of_admissible (s.allowed a ha))

namespace DisplayColumns

variable {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)

def outputVertex : IntegralVertex (fun q : EmbeddingReturn E.1 => q.shot a.cold.target) 1 where
  system := a.cold.target.toArithmeticSystem
  integral := a.a.cold_integral a.b a.cold
  moves q := by
    simp only [Motion.frame, _root_.map_one, Motion.read, inv_one, one_mul, mul_one]
    change _ = (a.cold.live.root.shot q).move 0
    rw [a.cold_move]
    exact (a.a.cold_transport a.b a.cold q.x q.y q.route).symm

/-- In particular the target move is exactly the final marked matrix
on the route in question, before reduction to any band. -/
theorem coldEdge_route (u v : E.1.Mark) (r : E.1.Route (E.1.loc u) (E.1.loc v)) :
    let C := a.coldEdge.cleared.val.map (Int.castRingHom ℤ_[2])
    C * (s.sourceVertex.integral.trZ u v r).val =
      (a.a.markedMatrix a.b u v r).val * C := by
  rw [← a.a.cold_trZ a.b a.cold]
  exact Arrow.cleared_route (i := s.root.n) (j := a.W) a.cold.agrees
    s.sourceVertex a.outputVertex u v r

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
