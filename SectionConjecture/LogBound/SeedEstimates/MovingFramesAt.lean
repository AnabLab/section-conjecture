import SectionConjecture.LogBound.SeedEstimates.GeometricMovingBounds
import SectionConjecture.LogBound.SeedEstimates.ColdLegFrame

/-!
# Continuous bases before the choice of origin

Choose the regular functions on the original plan. A change of integral
coordinates reindexes both degrees and multiplies the matrix by a fixed
matrix. It therefore works simultaneously on the same compact windows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide MarkedWires Matrix

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ D : Subtype P} {N : Generators d₀} {B : Tests N} {ok : Inputs P}

def LivePlan.MovingFramesAt (s : LivePlan ok D) (x : D.1.A) : Prop :=
  let y := fun z : EmbeddingReturn D.1 => z.y
  let _ : TopologicalSpace (EmbeddingReturn D.1) := TopologicalSpace.induced y inferInstance
  ∀ W : Set D.1.Mark, W.Nonempty → IsCompact W → (∀ z ∈ W, D.1.eval z x ≠ 0) →
    ∃ L M : EmbeddingReturn D.1 → BlockFrame s.root.n.α,
      (∀ v w, (L v).degree = (L w).degree) ∧
      (∀ v w, (M v).degree = (M w).degree) ∧
      ContinuousOn (fun z => (L z).mat) {z | z.y ∈ W} ∧
      ContinuousOn (fun z => (M z).mat) {z | z.y ∈ W} ∧
      ∀ z : EmbeddingReturn D.1, z.y ∈ W →
        (L z).tape = s.activeAtMark z ∧ (M z).tape = quiescent (s.root.shot z).H

theorem LivePlan.moving_frames_open (s : LivePlan (admissible d₀ B.selection) D) :
    ∃ x : D.1.A, x ≠ 0 ∧ s.MovingFramesAt x := by
  let y := fun z : EmbeddingReturn D.1 => z.y
  let : TopologicalSpace (EmbeddingReturn D.1) := TopologicalSpace.induced y inferInstance
  have ind : Topology.IsInducing y := ⟨rfl⟩
  obtain ⟨a, ha, _, active⟩ := s.active_root (B := B) ind
  obtain ⟨b, hb, _, dormant⟩ := s.dormant_root (B := B) ind
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  intro W ne comp reg
  have both (z) (hz : z ∈ W) : D.1.eval z a ≠ 0 ∧ D.1.eval z b ≠ 0 := by
    simpa only [_root_.map_mul, mul_ne_zero_iff] using reg z hz
  obtain ⟨L, dL, cL, eL⟩ := active W ne comp (fun z hz => (both z hz).1)
  obtain ⟨M, dM, cM, eM⟩ := dormant W ne comp (fun z hz => (both z hz).2)
  exact ⟨L, M, fun v w => (dL v).trans (dL w).symm, fun v w => (dM v).trans (dM w).symm,
    cL, cM, fun z hz => ⟨eL z hz, eM z hz⟩⟩

variable {s : LivePlan ok D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {p : CentralPlan ok D X F s}
    {C : Matrix s.root.n J ℚ} (c : ColdCoordinates p C)

theorem ColdCoordinates.moving_frames {x : D.1.A} (raw : s.MovingFramesAt x) :
    c.live.MovingFramesAt x := by
  let y := fun z : EmbeddingReturn D.1 => z.y
  let : TopologicalSpace (EmbeddingReturn D.1) := TopologicalSpace.induced y inferInstance
  intro W ne comp reg
  obtain ⟨L, M, dL, dM, cL, cM, eq⟩ := raw W ne comp reg
  have cont (A : EmbeddingReturn D.1 → BlockFrame s.root.n.α)
      (hA : ContinuousOn (fun z => (A z).mat) {z | z.y ∈ W}) :
      ContinuousOn (fun z => (c.legFrame (A z)).mat) {z | z.y ∈ W} := by
    have perm := (continuous_id (X := Matrix s.root.n.α s.root.n.α ℂ)).matrix_submatrix
      c.numbering.symm c.numbering.symm
    let T := c.q.β.map (algebraMap ℚ ℂ) * MatrixApprox.basisMap ℂ c.numbering.symm
    exact ((continuous_const (y := T)).matrix_mul perm).comp_continuousOn hA
  refine ⟨fun z => c.legFrame (L z), fun z => c.legFrame (M z),
    fun v w => congrArg (fun f => f ∘ c.numbering.symm) (dL v w),
    fun v w => congrArg (fun f => f ∘ c.numbering.symm) (dM v w), cont L cL, cont M cM, ?_⟩
  intro z hz
  let f := FlagInterpolation.push (c.q.β.map (algebraMap ℚ ℂ))
  exact ⟨(c.legFrame_tape (L z)).trans ((congrArg f (eq z hz).1).trans (c.active z).symm),
    (c.legFrame_tape (M z)).trans ((congrArg f (eq z hz).2).trans (c.dormant z).symm)⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
