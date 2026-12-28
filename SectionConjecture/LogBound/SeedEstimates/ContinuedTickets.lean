import SectionConjecture.LogBound.SeedEstimates.HorizontalTickets
import SectionConjecture.LogBound.MarkedCharts.TicketContinuation

/-!
# Horizontal tickets read at a common evaluation

Trmark 372–379 and 397–405. Keep each endpoint correction at its
original mark. Continue the two tickets in the middle quotient together,
then measure them in any one chart over the common evaluation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix Transport JointPlan.Centres JointPlan.Centres.Restriction
open AlgebraicGeometry MarkedCharts LevelTorsors EtalePathAction FlagChanges

attribute [local instance] Clarity.holds

namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {X : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)
    {W : FI} {m n : ℕ}

variable {H : Hall} (f : Pass H D.1)

namespace Pair

variable {a f} {j : ℕ} (m₀ : a.Pair f j)
variable (v w : H.Mark) (r : H.Route (H.loc v) (H.loc w))
    (z : Line (H.loc H.zero).toRingHom (H.loc w).toRingHom)
    (x : H.Fiber v m₀.U) (y : H.Fiber w m₀.U) {k : ℕ}

variable {t : H.A →+* ℂ} (c : Line (H.loc w).toRingHom t)
    (q : Line (H.loc H.zero).toRingHom t)

/-- Move the target ticket and the incoming source ticket by the same
continuation, retaining both changes from the integral frame. -/
def continued (hk : k ≤ j) : GL s.root.n.α (ZMod (2 ^ k)) :=
  (LevelTorsors.reduce hk (m₀.changeAt w y))⁻¹ *
    ((LevelTorsors.reduce hk (m₀.input.matrix q (EtalePathAction.sol c y)))⁻¹ *
      LevelTorsors.reduce hk (m₀.input.matrix q (EtalePathAction.sol c (r.sol x)))) *
    LevelTorsors.reduce hk (m₀.changeAt v x)

/-- The initial and final reference paths are independent. -/
theorem continued_eq (hk : k ≤ j) :
    m₀.continued v w r x y c q hk = m₀.readTickets v w r z x y hk := by
  unfold continued readTickets
  rw [m₀.input.relative_continue z q c hk y (r.sol x)]

end Pair
end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
