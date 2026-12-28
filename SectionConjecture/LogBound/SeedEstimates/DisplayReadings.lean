import SectionConjecture.LogBound.SeedEstimates.MarkedLanding
import SectionConjecture.LogBound.SeedEstimates.PreparedTilt
import SectionConjecture.LogBound.SeedEstimates.WindowFlags
import SectionConjecture.LogBound.JointPlan.Centres.ScalarReadings

/-!
# The four ordinary readings of a marked window

Fix an integral splitting first. On any return in the window at which
the moving comparison holds, use the same lift for the two moving tapes
and attach the two independent scalar tapes. The resulting raw bases
still have the window as their source after adapting the full matrices.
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

namespace DisplayColumns

/-- The forgotten coordinates, basis and restriction are fixed across bands. -/
def side : WireSide a.W h d R band := ⟨a.u, b, forgotten, poly⟩

variable {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (w : (a.cold.live.table π onto).Window a.cold.live.plan)
    {I X O : FI} {J : Ranks.Hodge h d R}
    {A : HodgeData (systems a.W h d R I X O).shape J} {arc : Bool} {loc : Location A arc}

set_option maxHeartbeats 400000 in
/-- No relation between the two scalar frames is imposed beyond their
tests on the graph. Adapted replacements can use any conversion allowance. -/
theorem block_readings (src : w.SourceGoal) (hb : w.b = 1)
    (v : EmbeddingReturn D.1) (hv : v ∈ w.W) (E : Extension loc)
    (moving : p.ReadsAt v E)
    (L G : BlockFrame (LongScalar (systems a.W h d R I X O)))
    (act : ∀ k P' D' i t x n o, E.movingActive k P' D' →
      (scalarVector (W := a.W) D' i t x n o ∈ L.tape k ↔ E.scalarActive k P' D' i t x n o))
    (dorm : ∀ k D' i t x n o, scalarVector (W := a.W) D' i t x n o ∈ G.tape k ↔
      E.scalarDormant k D' i t x n o) :
    ∃ Q : BlockBases (systems a.W h d R I X O),
      Q.scalar = L ∧ Q.dormantScalar = G ∧ Q.Readings (a.side b forgotten poly) E ∧
        ∀ M, Q.Presents M → w.Source v M := by
  obtain ⟨Q, hL, hG, hs, read⟩ := a.moving_blocks b π onto w src hb v hv L G 0
  refine ⟨Q, hL, hG, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k P' D'
    exact (read k P' D').1.trans (moving k P' D').1
  · intro k P' D'
    exact (read k P' D').2.trans (moving k P' D').2
  · rw [hL]
    exact act
  · rw [hG]
    exact dorm
  · intro M showM
    exact w.source_of_presents hs showM

set_option maxHeartbeats 400000 in
/-- Specialize the four tests to the actual two-variable factorial ramp. -/
theorem factorial_readings (src : w.SourceGoal) (hb : w.b = 1)
    (v : EmbeddingReturn D.1) (hv : v ∈ w.W) (loc : Location A arc)
    (y : A.outputVariables.α → ℂˣ) (L : A.outputVariables.α → ℂ)
    (l j : A.outputVariables.α) :
    let u := fun i : Fin R => FactorialColumns.rampAt y l j R (i.val + 1)
    let E := Extension.ofTorus loc tatePeriodUnit y L u
    p.ReadsAt v E →
      ∃ Q : BlockBases (systems a.W h d R I X O),
        Q.Readings (a.side b forgotten poly) E ∧ ∀ M, Q.Presents M → w.Source v M := by
  intro u E hm
  obtain ⟨C, G, hc, hg⟩ := factorial_scalar_frames loc tatePeriodUnit y L l j
  obtain ⟨Q, _, _, readings, source⟩ :=
    a.block_readings b forgotten poly π onto w src hb v hv E hm C G hc hg
  exact ⟨Q, readings, source⟩

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
