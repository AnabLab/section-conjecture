import SectionConjecture.LogBound.SeedEstimates.MovingReadings

/-!
# Moving blocks for the two flags of one lift

Choose the window in the prepared Betti coordinates. The two scalar
bases can be specified independently of the moving calculation. Both
readings use the same integral splitting at every step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres FlagInterpolation

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D Y F s} (a : DisplayColumns p) (b : a.u.Basis)

namespace DisplayColumns

open JointPlan.Centres.WireSide JointPlan.Centres.Restriction

set_option maxHeartbeats 400000 in
/-- Realize the moving flags on literal block matrices with the prescribed
scalar bases. The marker is the one obtained from the filtered lattice. -/
theorem moving_blocks {ι : Type} [Finite ι]
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (w : (a.cold.live.table π onto).Window a.cold.live.plan) (src : w.SourceGoal)
    (hb : w.b = 1) {I X O : FI} (z : EmbeddingReturn D.1) (hz : z ∈ w.W)
    (A G : BlockFrame (LongScalar (systems a.W h d R I X O))) (cost : ℝ) :
    ∃ Q : BlockBases (systems a.W h d R I X O),
      Q.scalar = A ∧ Q.dormantScalar = G ∧ w.Source z (Q.matrices a.marker cost) ∧
      ∀ (t : ℤ) (P' : Request h d → ℂ) (D' : Coeff h d R → ℂ),
      ((∃ u, b.movingVector u P' D' ∈ Q.moving.tape t) ↔
        Sum.elim P' D' ∈ push (Y.P z.y).val (p.evaluate (D.1.eval z.y)) t) ∧
      ((∃ u, b.movingVector u P' D' ∈ Q.dormantMoving.tape t) ↔
        Sum.elim P' D' ∈ quiescent (z.shot Y).H t) := by
  obtain ⟨Q, ha, hg, hs⟩ := (src (a.cold.live.exhibits π onto)).1
    (I := I) (X := X) (O := O) (h := h) (t := d) (r := R) z hz A G a.marker cost
  refine ⟨Q, ha, hg, hs, ?_⟩
  intro t P' D'
  have read := a.window_readings b π onto w src z _ hs
    (BlockBases.raw (Q.presents_matrices a.marker cost)) t P' D'
  have clearChange (F : Tape ℂ a.W.α) : push (w.b⁻¹).val F = F := by
    rw [hb, inv_one, Units.val_one]
    exact FlagInterpolation.push_one F
  rw [clearChange, clearChange] at read
  exact read

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
