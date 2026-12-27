import SectionConjecture.LogBound.SeedEstimates.AdjustedColumns
import SectionConjecture.LogBound.JointPlan.Centres.AdjustedDisplay
import SectionConjecture.LogBound.SeedEstimates.ColdCoordinates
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

/-- Identify the rational transport of the very panel used for the cold
vertex. Its coordinate arrow is the inverse of the displayed columns. -/
theorem cold_transport (c : ColdCoordinates p (a.rationalColumns b))
    (v w : D.1.Mark) (q : D.1.Route (D.1.loc v) (D.1.loc w)) :
    GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (a.markedMatrix b v w q) =
      c.target.tr v w q := by
  let φ := algebraMap ℚ ℚ_[2]
  have left : c.q.β.map φ * (a.rationalColumns b).map φ = 1 := by
    rw [← Matrix.map_mul, c.left, Matrix.map_one _ (map_zero _) (map_one _)]
  have eq := congrArg (fun M => c.q.β.map φ * M) (a.rationalColumns_square b v w q)
  dsimp only [φ] at eq left
  rw [← Matrix.mul_assoc, ← c.q.ar v w q, Matrix.mul_assoc, left, Matrix.mul_one,
    ← Matrix.mul_assoc, left, Matrix.one_mul] at eq
  exact Units.ext eq.symm

/-- In particular the cold panel is integral in these coordinates. -/
theorem cold_integral (c : ColdCoordinates p (a.rationalColumns b)) :
    c.target.toArithmeticSystem.Integral :=
  fun v w q => ⟨a.markedMatrix b v w q, a.cold_transport b c v w q⟩

theorem cold_trZ (c : ColdCoordinates p (a.rationalColumns b))
    (v w : D.1.Mark) (q : D.1.Route (D.1.loc v) (D.1.loc w)) :
    (a.cold_integral b c).trZ v w q = a.markedMatrix b v w q :=
  ArithmeticSystem.Integral.up_injective
    (((a.cold_integral b c).up_trZ v w q).trans (a.cold_transport b c v w q).symm)

include hm hn

set_option maxHeartbeats 400000 in
theorem rationalColumns_bijective : Function.Bijective (a.rationalColumns b).mulVec := by
  rw [a.rationalColumns_display b]
  refine displayColumns_bijective ((fromFrame a.frame).comp (a.adjusted m n).subtype) ?_ ?_ b
  · intro x y e
    exact Subtype.ext (fromFrame_injective a.frame e)
  · exact model_full (fromFrame a.frame) (fromFrame_full a.frame)
      a.clear.equations.rangeRestrict
      (a.clear.columns.comp a.clear.equations.rangeRestrict.ker.subtype) hm hn

/-- Use one cold panel for both flag tapes and every arithmetic path.
The inverse cyclotomic twist is measured on the projected route of the
scalar roots. -/
theorem jet_system (d : ℕ) :
    ∃ (c : ColdCoordinates p (a.rationalColumns b))
      (hY : (inverseTate c.target.toArithmeticSystem d).Integral),
      ∀ {H : Hall} (r : Pass D.1 H) v w q, hY.trZ v w q =
        (scale 2 (r.sendLift v w q))⁻¹ ^ d • a.markedMatrix b v w q := by
  obtain ⟨c⟩ := p.cold_coordinates _ (a.rationalColumns_bijective b hm hn)
  refine ⟨c, inverseTate_integral (a.cold_integral b c) d, ?_⟩
  intro H r v w q
  rw [inverseTate_trZ_sendLift (a.cold_integral b c) d v w q r, a.cold_trZ]

end CentralPlan.ArithmeticMarking

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
