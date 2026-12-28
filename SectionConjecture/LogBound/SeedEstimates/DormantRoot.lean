import SectionConjecture.LogBound.SeedEstimates.ContinuousPeriods
import SectionConjecture.LogBound.SeedEstimates.DormantSpread
import SectionConjecture.LogBound.SeedEstimates.DormantKernel
import SectionConjecture.LogBound.JointPlan.Centres.RawBlocks

/-!
# A continuous dormant basis on the landing window

Multiply the single regular de Rham matrix by the continuous period.
Only the resulting tape is compared with the pointwise Hodge grading.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres.WireSide
open scoped Classical

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}
    [TopologicalSpace (EmbeddingReturn E.1)]

set_option maxHeartbeats 400000 in
theorem LivePlan.dormant_root (s : LivePlan (admissible d B.selection) E)
    (ind : Topology.IsInducing (fun p : EmbeddingReturn E.1 => p.y)) :
    ∃ x : E.1.A, x ≠ 0 ∧ ∃ deg : s.root.n.α → ℤ, ∀ W : Set E.1.Mark, W.Nonempty →
      IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
      ∃ M : EmbeddingReturn E.1 → BlockFrame s.root.n.α,
        (∀ z, (M z).degree = deg) ∧ ContinuousOn (fun z => (M z).mat) {z | z.y ∈ W} ∧
          ∀ z : EmbeddingReturn E.1, z.y ∈ W → (M z).tape = quiescent (s.root.shot z).H := by
  have : IsNoetherianRing E.1.A := Algebra.FiniteType.isNoetherianRing E.1.E E.1.A
  let q : EmbeddingReturn E.1 := ⟨E.1.zero, E.1.zero, RingHom.id _, rfl⟩
  have hq : Function.Injective (E.1.eval q.y) := by
    change Function.Injective (E.1.eval E.1.zero)
    rw [Hall.eval, E.1.loc_zero]
    exact E.1.generic
  obtain ⟨x, A, deg, hx, read⟩ := (s.plan.dormantColumns s.returnCharts).frame_open q hq
  let U (z : EmbeddingReturn E.1) := A.map (E.1.eval z.y)
  let V (z : EmbeddingReturn E.1) := (s.root.shot z).P.val * U z
  let M (z : EmbeddingReturn E.1) : BlockFrame s.root.n.α :=
    if h : E.1.eval z.y x ≠ 0 then
      ⟨deg, V z, (s.root.shot z).P.isUnit.mul (read z h).1⟩
    else ⟨deg, 1, isUnit_one⟩
  have mat (z : EmbeddingReturn E.1) (hz : E.1.eval z.y x ≠ 0) : (M z).mat = V z := by
    simp only [M, dif_pos hz]
  have degree (z : EmbeddingReturn E.1) : (M z).degree = deg := by
    unfold M
    split <;> rfl
  refine ⟨x, hx, deg, fun W _ hc reg => ⟨M, degree, ?_, ?_⟩⟩
  · obtain ⟨_, ev⟩ := compact_landings (E := E.1) ind hc
    have hU : Continuous U := continuous_matrix fun i j => ev (A i j)
    have hV : Continuous V := (s.period_continuous ind.continuous).matrix_mul hU
    exact hV.continuousOn.congr fun z hz => mat z (reg z.y hz)
  · intro z hz
    have h := reg z.y hz
    rw [BlockFrame.tape, mat z h, degree, PointComparison.H, quiescent_mu]
    exact (read z h).2.symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
