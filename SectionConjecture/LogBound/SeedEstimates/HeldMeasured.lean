import SectionConjecture.LogBound.SeedEstimates.HeldRecord
import SectionConjecture.LogBound.SeedEstimates.HeldRegistration

/-!
# A registered reading at a prescribed return

The lifted polygon lies in the compact set of the tape test. The moving
frames are bounded on the larger set containing the reference origin.
Read the sampled record at the belt depth using the final part of the
polygon, keeping the embedding return supplied for the grid.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags MarkedWires
open TraceCharts JointPlan.ProbeProducts Restriction DigitWindows
open scoped Alphabet

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    [Tangent.Current] {ok : Inputs Pd} {s : LivePlan ok D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I}
    {p : CentralPlan ok D X F s}
    {C₀ : Matrix s.root.n J ℚ} (cold : ColdCoordinates p C₀)
    {chart : JetChart t D.1} {W : Set D.1.Mark} {o : D.1.Mark}
    {a b : s.root.n.α → ℤ} {r cost bound : ℝ}
    {M L : EmbeddingReturn D.1 → BlockFrame s.root.n.α}
    {I₀ X₀ O₀ : FI}

set_option maxHeartbeats 400000 in
/-- Apply to either side with the record from `HeldReading.at_sample`.
The display and the scalar equation may use different Hodge data.
The physical mark remains in the original compact set. -/
theorem ColdCoordinates.held_measured
    (active : chart.OnPath (E := D) (insert o W) s.activeAtMark a M r cost)
    (dormant : chart.OnPath (E := D) (insert o W)
      (fun v => quiescent (s.root.shot v).H) b L r cost)
    (bounded : ∀ v : EmbeddingReturn D.1, v.y ∈ insert o W →
      (M v).Bounded bound ∧ (L v).Bounded bound)
    (hc : 1 ≤ cost)
    {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Function.Surjective π}
    (win : Bare.Window (cold.live.table π onto) cold.live.plan)
    (window : win.W = {v | v.y ∈ insert o W}) (hs : win.Specializes)
    {band : CentralBand} (side : WireSide cold.live.root.n h d R band)
    {B : ℝ} (hB : 1 ≤ B) (change : win.b = 1 ∨ ∃ z : Fin h → ℤ,
      win.b = side.basis.pathGL (translateGL d z) ∧ side.pathCost z ≤ B)
    {k : ℕ} {x : ℝ} {ρ : D.1.A → ℂ} {m : C(unitInterval, D.1.Mark)}
    (held : chart.Held W r (x + k) ρ m)
    (z v : EmbeddingReturn D.1) (mid : z.y = m receiverHalf) (finish : v.y = m 1)
    {M₀ : WireSide.Matrices cold.live.root.n I₀ X₀ O₀ h d R}
    (raw : RawBlocks M₀) (land : win.Lands v raw.activeMoving raw.dormantMoving)
    {H₁ : Ranks.Hodge h d R} {A₁ : HodgeData (Restriction.systems cold.live.root.n h d R I₀ X₀ O₀).shape H₁}
    {radius : ℕ} {energy : ℝ} {display : Display (Restriction.systems cold.live.root.n h d R I₀ X₀ O₀).shape}
    (fits : FullLift.bounded radius (LongBlocks.ofRaw A₁ energy raw) display)
    {H₀ : Ranks.Hodge h d R} {A₀ : HodgeData (Restriction.systems cold.live.root.n h d R I₀ X₀ O₀).shape H₀} {e : Bool}
    {loc : Location A₀ e} {j : Fin R}
    {y : A₀.outputVariables.α → ℂˣ} {Y : A₀.outputVariables.α → ℂ}
    {u f : A₀.outputVariables.α} {hR : 1 < R} {anchor : Fin h} {scale : ℂ}
    (record : SampledRecordAt (A := A₀) loc j y Y u f hR anchor scale k x
      (B * (cold.legFactor * cost)) (B * (cold.legFactor * bound)) raw) :
    z.y ∈ W ∧ (∀ a, D.1.eval z.y a = ρ a) ∧
      win.HeldRegistration (A := A₀) z raw display
        (B * (cold.legFactor * cost)) (B * (cold.legFactor * bound))
        k x loc j y Y u f hR anchor scale := by
  have atDepth : chart.Held W r x ρ m :=
    held.mono (Set.Subset.refl W) (le_add_of_nonneg_right (Nat.cast_nonneg k))
  obtain ⟨mem, read, P, Q, hit, move, rec₀⟩ :=
    cold.held_record (A₀ := A₀) (loc := loc) (j := j)
      active dormant bounded hc win window side hB change (Set.subset_insert o W)
      atDepth z v mid finish raw land record
  exact ⟨mem, read, win.held_registration (A₀ := A₁) (A := A₀) hs raw fits hit move rec₀⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
