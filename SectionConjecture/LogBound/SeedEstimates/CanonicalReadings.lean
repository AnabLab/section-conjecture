import SectionConjecture.LogBound.SeedEstimates.DisplayReadings
import SectionConjecture.LogBound.JointPlan.Centres.PolynomialShear

/-!
# The prescribed polynomial extension on a marked window

The top-order correction retains the entire product on each copied
polynomial. Its pullback describes the raw scalar flag on the full
coordinate space, even before restricting to the graph. On the graph,
all the lower readings follow by truncation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide
open JointPlan.Centres.Restriction MarkedWires Equations.Jet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D Y F s} (a : DisplayColumns p) (b : a.u.Basis)
    {band : CentralBand} (forgotten : a.u.forgotten.α → ℝ)
    (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (w : (a.cold.live.table π onto).Window a.cold.live.plan)
    {I X O : FI} {J : Ranks.Hodge h d R}
    {A : HodgeData (systems a.W h d R I X O).shape J} {arc : Bool}

namespace DisplayColumns

set_option maxHeartbeats 400000 in
/-- Read the four blocks with a prescribed correction. The last
equivalence includes all vectors in the long scalar block. -/
theorem polynomial_readings (src : w.SourceGoal) (hb : w.b = 1)
    (v : EmbeddingReturn D.1) (hv : v ∈ w.W) (loc : Location A arc)
    (y : A.outputVariables.α → ℂˣ) (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)
    (hu : ∀ (i j : Fin R) (hij : i.val ≤ j.val),
      Ambient.cut (Nat.succ_le_succ hij) (u j).val = (u i).val)
    (j : Fin R) (hj : j.val + 1 = R) :
    let E := Extension.ofTorus loc tatePeriodUnit y L u
    p.ReadsAt v E →
      ∃ Q : BlockBases (systems a.W h d R I X O),
        Q.Readings (a.side b forgotten poly) E ∧ (∀ M, Q.Presents M → w.Source v M) ∧
        ∀ k D' i t x n o, scalarVector (W := a.W) D' i t x n o ∈ Q.scalar.tape k ↔
          polynomialShear E j (Param.mk 0 D' i t x n o) ∈ dormantBox E k := by
  intro E hm
  obtain ⟨C, full, act⟩ := polynomial_scalar_frame loc tatePeriodUnit y L u (by
    intro i j hij q hq eq
    have cut := Extension.ofTorus_cut_scalar loc tatePeriodUnit y L u
      (Nat.le_of_lt hij) (hu i j (Nat.le_of_lt hij)) q hq
    rw [eq, map_zero] at cut
    exact cut.symm) j hj
  obtain ⟨G, dorm⟩ := dormant_scalar_frame E
  obtain ⟨Q, hC, _, readings, source⟩ :=
    a.block_readings b forgotten poly π onto w src hb v hv E hm C G act dorm
  refine ⟨Q, readings, source, ?_⟩
  rw [hC]
  exact full

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
