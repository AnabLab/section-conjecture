import SectionConjecture.LogBound.SeedEstimates.HorizontalTickets

/-!
# Prescribed desk marks at the endpoints of a ticket

Trmark 372–379. A projected mark and a prescribed mark at the same desk point
differ by a Betti change. Keep these two changes outside the ticket matrix so they
do not depend on the choice of the two tickets or of the intervening route.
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

/-- The dyadic change from one mark to another at the same point lifts the Betti change in
the original rational frame. -/
theorem input_change (u v : D.1.Mark) (e : D.1.loc u = D.1.loc v) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) a.frame *
        GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (a.input u v (D.1.dock e)) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (p.source.shift u v e) *
        GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) a.frame := by
  rw [a.square, ArithmeticSystem.tr_dock]

/-- Transport a matrix read at the projected marks to the prescribed marks along the
specified desk route. The source correction acts on the right. -/
theorem change_ends (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w))
    (u t : D.1.Mark) (ev : D.1.loc u = D.1.loc v) (ew : D.1.loc w = D.1.loc t)
    (q : D.1.Route (D.1.loc u) (D.1.loc t))
    (hq : q = ((D.1.dock ev).trans r).trans (D.1.dock ew))
    {i : ℕ} {M : GL s.root.n.α (ZMod (2 ^ i))}
    (read : M = GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input v w r)) :
    GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input u t q) =
      GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input w t (D.1.dock ew)) *
        (M * GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input u v (D.1.dock ev))) := by
  subst q
  rw [read, a.input_trans u w t, a.input_trans u v w, map_mul, map_mul]

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
