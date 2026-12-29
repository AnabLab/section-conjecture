import SectionConjecture.LogBound.SeedEstimates.AmbientMovingColumns
import SectionConjecture.LogBound.SeedEstimates.ColdLiftedLegs

/-!
# Moving columns on the short path from the physical point to the retained point

The compact set and the bounds for its two moving frames precede
the ordered mesh. Apply the variation estimate on this short path.
There is no contribution to its length from the earlier path from
the reference origin to the retained point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags MarkedWires
open FlagInterpolation (Tape push)

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    [Tangent.Current] {ok : Inputs Pd} {s : LivePlan ok D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I}
    {p : CentralPlan ok D X F s}
    {C₀ : Matrix s.root.n J ℚ} (cold : ColdCoordinates p C₀)
    {chart : JetChart t D.1} {W : Set D.1.Mark}
    {a b : s.root.n.α → ℤ} {r cost bound : ℝ}
    {M L : EmbeddingReturn D.1 → BlockFrame s.root.n.α}

set_option maxHeartbeats 400000 in
/-- The constants used for the table are the products of the path
bound, the fixed rational change, and the original frame bounds.
The endpoint to be compared can be supplied after these constants. -/
theorem ColdCoordinates.physical_columns
    (active : chart.OnPath (E := D) W s.activeAtMark a M r cost)
    (dormant : chart.OnPath (E := D) W (fun v => quiescent (s.root.shot v).H) b L r cost)
    (bounded : ∀ v : EmbeddingReturn D.1, v.y ∈ W → (M v).Bounded bound ∧ (L v).Bounded bound)
    (hc : 1 ≤ cost)
    {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Function.Surjective π}
    (win : Bare.Window (cold.live.table π onto) cold.live.plan)
    (window : win.W = {v | v.y ∈ W})
    {band : CentralBand} (side : WireSide cold.live.root.n h d R band)
    {B : ℝ} (hB : 1 ≤ B) (change : win.b = 1 ∨ ∃ z : Fin h → ℤ,
      win.b = side.basis.pathGL (translateGL d z) ∧ side.pathCost z ≤ B)
    (leg : C(unitInterval, D.1.Mark)) (inside : ∀ w, leg w ∈ W)
    (small : ∀ w, ‖chart.ordinarySlots (leg w) - chart.ordinarySlots (leg 0)‖ < r)
    (u v : EmbeddingReturn D.1) (start : u.y = leg 0) (finish : v.y = leg 1)
    {P Q : Tape ℂ cold.live.root.n.α} (land : win.Lands v P Q)
    {x : ℝ} (near : ‖chart.ordinarySlots (leg 1) - chart.ordinarySlots (leg 0)‖ ≤ Real.exp (-x)) :
    ∃ δ : ℝ, δ ≤ B * (cold.legFactor * cost) * Real.exp (-x) ∧
      ∃ U V : Tape ℂ cold.live.root.n.α, win.Lands u U V ∧
        MovingColumns P U δ (B * (cold.legFactor * bound)) ∧
        MovingColumns Q V δ (B * (cold.legFactor * bound)) := by
  have ma : chart.LegCost (D := D) M cost leg v := by
    intro z hz
    exact active.2.2 leg leg.continuous 0 1 inside small z v hz finish
  have ml : chart.LegCost (D := D) L cost leg v := by
    intro z hz
    exact dormant.2.2 leg leg.continuous 0 1 inside small z v hz finish
  let m := fun z => cold.legFrame (M z)
  let l := fun z => cold.legFrame (L z)
  have tapes (z : EmbeddingReturn D.1) (hz : z.y ∈ W) :
      (m z).tape = cold.live.activeAtMark z ∧ (l z).tape = quiescent (cold.live.root.shot z).H := by
    let f := push (cold.q.β.map (algebraMap ℚ ℂ))
    exact ⟨(cold.legFrame_tape (M z)).trans
        ((congrArg f (active.2.1 z hz)).trans (cold.active z).symm),
      (cold.legFrame_tape (L z)).trans
        ((congrArg f (dormant.2.1 z hz)).trans (cold.dormant z).symm)⟩
  have deg (z) : (m z).degree = a ∘ cold.numbering.symm ∧
      (l z).degree = b ∘ cold.numbering.symm :=
    ⟨congrArg (fun e => e ∘ cold.numbering.symm) (active.1 z),
      congrArg (fun e => e ∘ cold.numbering.symm) (dormant.1 z)⟩
  have paid := cold.live.displacement_columns win chart side hB change window deg tapes
    (fun z hz => ⟨cold.legFrame_bounded (bounded z hz).1, cold.legFrame_bounded (bounded z hz).2⟩)
    leg (inside 0) land ⟨cold.legFrame_cost ma, cold.legFrame_cost ml⟩ u start
  have nonneg := (show (0 : ℝ) ≤ 1 from zero_le_one).trans
    (one_le_mul_of_one_le_of_one_le cold.legFactor_ge hc)
  refine ⟨B * (cold.legFactor * cost *
    ‖chart.ordinarySlots (leg 1) - chart.ordinarySlots (leg 0)‖), ?_, paid⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left near (mul_nonneg (zero_le_one.trans hB) nonneg)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
