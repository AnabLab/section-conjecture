import SectionConjecture.LogBound.MarkedCharts.Transported
import SectionConjecture.LogBound.SeedEstimates.ArithmeticMarking

/-!
# Finite frames of the original integral input

Trmark 189–211, 372–379. The rational lattice belongs to the marked
diagram and precedes adjustment for its quotient. Its integral route
action supplies one finite frame factor at any requested depth.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix Transport MarkedCharts LevelTorsors
open AlgebraicGeometry EtalePathAction
open scoped Alphabet

attribute [local instance] Clarity.holds

namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)

/-- The rational frame used in the clearing, on the unadjusted system.
The same conjugation is made on arithmetic routes and Betti changes. -/
def original : ArithmeticSystem 2 D.1 s.root.n.α :=
  let B := GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) a.frame
  let Y := p.source.toArithmeticSystem
  { tr := fun v w r => B⁻¹ * (Y.tr v w r * B)
    shift := fun v w h => a.frame⁻¹ * (Y.shift v w h * a.frame)
    continuous_tr := fun v w => continuous_const.mul ((Y.continuous_tr v w).mul continuous_const)
    tr_trans := by
      intro v w u r t
      rw [Y.tr_trans]
      group
    tr_sail := by
      intro v w q
      rw [Y.tr_sail, one_mul, inv_mul_cancel]
    tr_dock := by
      intro v w e
      rw [Y.tr_dock, map_mul, map_mul, map_inv] }

/-- The chosen rational frame makes the system integral at two. -/
theorem integral : a.original.Integral := by
  intro v w r
  exact ⟨a.input v w r, eq_inv_mul_iff_mul_eq.mpr (a.square v w r)⟩

theorem integral_tr (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w)) :
    a.integral.trZ v w r = a.input v w r := by
  apply ArithmeticSystem.Integral.up_injective
  rw [ArithmeticSystem.Integral.up_trZ]
  exact (eq_inv_mul_iff_mul_eq.mpr (a.square v w r)).symm

variable {H : Hall} (f : Pass H D.1)

/-- In the pulled system the matrix is computed on the original desk.
In particular the two endpoints use the marks of the very same pass. -/
theorem integral_pull (v w : H.Mark) (r : H.Route (H.loc v) (H.loc w)) :
    (a.integral.pull f).trZ v w r =
      a.input (f.lift v) (f.lift w) (f.sendLift v w r) := by
  rw [← a.integral_tr]
  apply ArithmeticSystem.Integral.up_injective
  rw [ArithmeticSystem.Integral.up_trZ, ArithmeticSystem.Integral.up_trZ]
  rfl

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
