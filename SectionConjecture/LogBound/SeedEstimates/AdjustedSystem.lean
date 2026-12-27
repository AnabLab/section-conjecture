import SectionConjecture.LogBound.SeedEstimates.AdjustedColumns
import SectionConjecture.LogBound.JointPlan.Centres.AdjustedDisplay
import SectionConjecture.LogBound.MarkedCharts.ColumnSystem
import SectionConjecture.LogBound.MarkedCharts.InverseTate

/-!
# One arithmetic system at every precision of the adjusted input

For #2720, trmark 7–31 and 188–220. Use the same rational columns
as in the flag display. The induced integral system, with an inverse
Tate twist, provides the original moving factor for the jet comparison.
The marking and the twist are fixed before the level or path is chosen.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix Transport JointPlan.Centres.ClearedLattice MarkedCharts
open PeriodLemmas.Kummer RationalRead

attribute [local instance] Clarity.holds etaleAnFacts PeriodSystems.TateCharacter.Theory.holds

namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)
    {J : Type} [Fintype J] [DecidableEq J] {m n : ℕ}
    (b : Module.Basis J ℤ (a.adjusted m n)) (hm : 0 < m) (hn : 0 < n)

/-- The columns in the arithmetic square are precisely the rational
columns used for the weight filtration. -/
theorem rationalColumns_display :
    a.rationalColumns b =
      displayColumns ((fromFrame a.frame).comp (a.adjusted m n).subtype) b := by
  ext i j
  rfl

include hm hn

theorem rationalColumns_bijective : Function.Bijective (a.rationalColumns b).mulVec := by
  rw [a.rationalColumns_display b]
  exact displayColumns_bijective _
    ((fromFrame_injective a.frame).comp (a.adjusted m n).subtype_injective)
    (model_full _ (fromFrame_full a.frame) _ _ hm hn) b

/-- Realize the adjusted integral action on a single system. -/
theorem adjusted_system :
    ∃ (Y : ArithmeticSystem 2 D.1 J) (hY : Y.Integral),
      ∀ v w q, hY.trZ v w q = a.markedMatrix b v w q :=
  system_of_columns p.source.toArithmeticSystem (a.rationalColumns b)
    (a.rationalColumns_bijective b hm hn) (a.markedMatrix b) (a.rationalColumns_square b)

/-- The inverse cyclotomic twist is measured on the same projected
route as the generator in the scalar covers. -/
theorem jet_system (d : ℕ) :
    ∃ (Y : ArithmeticSystem 2 D.1 J) (hY : Y.Integral),
      ∀ {H : Hall} (r : Pass D.1 H) v w q, hY.trZ v w q =
        (scale 2 (r.sendLift v w q))⁻¹ ^ d • a.markedMatrix b v w q := by
  obtain ⟨Y, hY, tr⟩ := a.adjusted_system b hm hn
  refine ⟨inverseTate Y d, inverseTate_integral hY d, ?_⟩
  intro H r v w q
  rw [inverseTate_trZ_sendLift hY d v w q r, tr]

end CentralPlan.ArithmeticMarking

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
