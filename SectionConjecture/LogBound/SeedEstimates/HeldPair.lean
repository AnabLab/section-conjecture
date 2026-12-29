import SectionConjecture.LogBound.SeedEstimates.HeldRecord
import SectionConjecture.LogBound.SeedEstimates.WindowPathChange

/-!
# Reading both held marks on one nominated table

Choose the terminal jet from the nomination before applying either
sampled display. The identity window and the translated window retain
their own landing conditions at the physical marks.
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

open TraceCharts Restriction DigitWindows
open scoped Alphabet

open FactorialColumns (torusAt)

set_option maxHeartbeats 400000 in
/-- Both readings use the same depth, column bounds and terminal jet.
The matrices in the conclusion are the two entries of the retained table. -/
theorem ColdCoordinates.held_pair
    (active : chart.OnPath (E := D) W s.activeAtMark a M r cost)
    (dormant : chart.OnPath (E := D) W (fun v => quiescent (s.root.shot v).H) b L r cost)
    (bounded : ∀ v : EmbeddingReturn D.1, v.y ∈ W → (M v).Bounded bound ∧ (L v).Bounded bound)
    (hc : 1 ≤ cost)
    {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Function.Surjective π}
    (win : Bare.Window (cold.live.table π onto) cold.live.plan)
    (window : win.W = {v | v.y ∈ W})
    (identity : win.b = 1)
    {band : CentralBand} (main arc : WireSide cold.live.root.n h d R band)
    (B : ℝ) (hB : 1 ≤ B) (offset : Fin h → ℤ) (path : arc.pathCost offset ≤ B)
    {I₀ X₀ O₀ : FI} {H₀ : Ranks.Hodge h d R}
    {band₀ : Scales.Band} {energy allowance : ℝ}
    {K₀ : Type} [Field K₀] [CharZero K₀] [Algebra.IsAlgebraic ℚ K₀]
    {ν : ℕ → K₀ →+* ℂ} {w κ : ℕ → ℕ} {σ : ℕ → ℝ} {n i : ℕ}
    {block : LiftPairing.BlockInput main arc band₀ energy ν w κ σ allowance n H₀ I₀ X₀ O₀ i}
    {z : LiftMatrices cold.live.root.n I₀ X₀ O₀ h d R}
    {nom : z.Nomination main arc band₀ energy (w i) (κ i)}
    (matched : block.Matches z nom) (full : block.ScalarTapes)
    {W₀ : Set D.1.Mark} (sub : W₀ ⊆ W)
    {x : ℝ} {ρ : Bool → D.1.A → ℂ} (m : Bool → C(unitInterval, D.1.Mark))
    (held : ∀ e, chart.Held W₀ r x (ρ e) (m e))
    (v : Bool → EmbeddingReturn D.1) (finish : ∀ e, (v e).y = m e 1)
    (tab : Σ u : LiftMatrices cold.live.root.n I₀ X₀ O₀ h d R,
      RawBlocks u.common × RawBlocks u.arc)
    (same : tab = ⟨z, nom.common, nom.arc⟩)
    (left : win.Lands (v false) tab.2.1.activeMoving tab.2.1.dormantMoving)
    (right : (win.rebase (arc.basis.pathGL (translateGL d offset))).Lands (v true)
      tab.2.2.activeMoving tab.2.2.dormantMoving) :
    ∃ j : Fin R, j.val + 1 = R ∧
    ∀ {yb zb ya za : block.data.outputVariables.α → ℂˣ}
      {Yb Zb Ya Za : block.data.outputVariables.α → ℂ} {ramp fac : block.data.outputVariables.α}
      {hR : 1 < R} {anchor : Fin h} {scale : ℂ} {k : ℝ},
      block.F = torusAt block.main tatePeriodUnit zb Zb ramp fac →
      block.G = torusAt block.arc tatePeriodUnit za Za ramp fac →
      SampledDisplayAt (A := block.data) block.main j yb zb Yb Zb ramp fac hR anchor scale k x
        (B * (cold.legFactor * cost)) (B * (cold.legFactor * bound)) →
      SampledDisplayAt (A := block.data) block.arc j ya za Ya Za ramp fac hR anchor scale k x
        (B * (cold.legFactor * cost)) (B * (cold.legFactor * bound)) →
      ∃ pb pa : EmbeddingReturn D.1,
        pb.y = m false receiverHalf ∧ pa.y = m true receiverHalf ∧
        (∀ a, D.1.eval pb.y a = ρ false a) ∧ (∀ a, D.1.eval pa.y a = ρ true a) ∧
        ∃ Pb Qb Pa Qa : Tape ℂ cold.live.root.n.α,
          win.Lands pb Pb Qb ∧
          (win.rebase (arc.basis.pathGL (translateGL d offset))).Lands pa Pa Qa ∧
          HeldMovement (B * (cold.legFactor * cost)) (B * (cold.legFactor * bound)) x
            tab.2.1.activeMoving tab.2.1.dormantMoving Pb Qb ∧
          HeldMovement (B * (cold.legFactor * cost)) (B * (cold.legFactor * bound)) x
            tab.2.2.activeMoving tab.2.2.dormantMoving Pa Qa ∧
          ReadRecordAt (A := block.data) block.main j yb Yb ramp fac hR anchor scale k x
            tab.1.common Pb Qb ∧
          ReadRecordAt (A := block.data) block.arc j ya Ya ramp fac hR anchor scale k x
            tab.1.arc Pa Qa := by
  subst tab
  obtain ⟨j, last, records⟩ := matched.sampled_records full
  refine ⟨j, last, ?_⟩
  intro yb zb ya za Yb Zb Ya Za ramp fac hR anchor scale k common arcEq sampleB sampleA
  obtain ⟨rb, ra⟩ := records common arcEq sampleB sampleA
  let point (e : Bool) : EmbeddingReturn D.1 :=
    ⟨m e receiverHalf, m e receiverHalf, RingHom.id _, rfl⟩
  obtain ⟨_, eb, Pb, Qb, lb, moveB, readB⟩ :=
    cold.held_record (A₀ := block.data) (loc := block.main) (j := j)
      active dormant bounded hc win window main hB (.inl identity)
      sub (held false) (point false) (v false) rfl (finish false) nom.common left rb
  let g : GL (cold.live.table π onto).root.n.α ℂ := arc.basis.pathGL (translateGL d offset)
  have changed : (win.rebase g).b = g := by
    change g * win.b = g
    rw [identity, _root_.mul_one]
  obtain ⟨_, ea, Pa, Qa, la, moveA, readA⟩ :=
    cold.held_record (A₀ := block.data) (loc := block.arc) (j := j)
      active dormant bounded hc (win.rebase g) window arc hB (.inr ⟨offset, changed, path⟩)
      sub (held true) (point true) (v true) rfl (finish true) nom.arc right ra
  exact ⟨point false, point true, rfl, rfl, eb, ea, Pb, Qb, Pa, Qa, lb, la, moveB, moveA, readB, readA⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
