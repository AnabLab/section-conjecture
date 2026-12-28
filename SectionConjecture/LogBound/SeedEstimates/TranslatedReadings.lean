import SectionConjecture.LogBound.SeedEstimates.TranslatedExpansion

/-!
# Moving and scalar blocks in the path coordinates of a lift

Use the inverse change in the window reading. It restores the same
chosen restriction before applying the original central comparison.
The change on the moving coefficient block is the identity, so the
scalar calculation still uses the original correction and last jet.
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

open Matrix FlagInterpolation

set_option maxHeartbeats 400000 in
/-- Read the four blocks with a prescribed correction. The last
equivalence includes all vectors in the long scalar block. -/
theorem translated_polynomial_readings (src : w.SourceGoal)
    (T : GL (Request h d) ℤ) (hb : w.b = b.pathGL T)
    (v : EmbeddingReturn D.1) (hv : v ∈ w.W) (loc : Location A arc)
    (y : A.outputVariables.α → ℂˣ) (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)
    (hu : ∀ (i j : Fin R) (hij : i.val ≤ j.val),
      Ambient.cut (Nat.succ_le_succ hij) (u j).val = (u i).val)
    (j : Fin R) (hj : j.val + 1 = R) :
    let E := Extension.ofTorus loc tatePeriodUnit y L u
    p.TranslatedAt T v E →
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
  obtain ⟨Q, hC, hG, hs⟩ := (src (a.cold.live.exhibits π onto)).1
    (I := I) (X := X) (O := O) (h := h) (t := d) (r := R) v hv C G a.marker 0
  have read := a.window_readings b π onto w src v _ hs
    (BlockBases.raw (Q.presents_matrices a.marker 0))
  rw [hb] at read
  refine ⟨Q, ⟨?_, ?_, ?_, ?_⟩, fun M showM => w.source_of_presents hs showM, ?_⟩
  · intro k P' D'
    exact (b.shifted_step T Q.moving.tape (push (Y.P v.y).val (p.evaluate (D.1.eval v.y)))
      k (fun P Q => (read k P Q).1) P' D').trans (hm k P' D').1
  · intro k P' D'
    exact (b.shifted_step T Q.dormantMoving.tape (quiescent (v.shot Y).H)
      k (fun P Q => (read k P Q).2) P' D').trans (hm k P' D').2
  · rw [hC]
    exact act
  · rw [hG]
    exact dorm
  · rw [hC]
    exact full

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
