import SectionConjecture.LogBound.SeedEstimates.ContinuousPeriods
import SectionConjecture.LogBound.SeedEstimates.ContinuousRoot
import SectionConjecture.LogBound.SeedEstimates.CentralKernel
import SectionConjecture.LogBound.SeedEstimates.LandingSource

/-!
# Active frames continuous in the actual returns

Choose an open and fixed column degrees before the centres. On this
open the window has a second display, obtained by evaluating the
specialized de Rham frame and multiplying by the actual period. The
ordinary tape, rather than the analytic frame itself, is what enters
the simultaneous estimates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres.WireSide

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}
    [TopologicalSpace (EmbeddingReturn E.1)]

theorem LivePlan.active_root (s : LivePlan (admissible d B.selection) E)
    (ind : Topology.IsInducing (fun p : EmbeddingReturn E.1 => p.y)) :
    ∃ x : E.1.A, x ≠ 0 ∧ ∃ deg : s.root.n.α → ℤ, ∀ W : Set E.1.Mark, W.Nonempty →
      IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
      ∃ M : EmbeddingReturn E.1 → BlockFrame s.root.n.α,
        (∀ z, (M z).degree = deg) ∧ ContinuousOn (fun z => (M z).mat) {z | z.y ∈ W} ∧
          ∀ z : EmbeddingReturn E.1, z.y ∈ W → (M z).tape = s.activeAtMark z := by
  let _ : HodgeMetric.Rules := HodgeMetric.rules
  obtain ⟨l, _⟩ := Requests.walk_charts.{0,0} (B := B) s.plan s.allowed
  obtain ⟨x, hx, deg, frames⟩ := (s.plan.onOpen l).continuous_root
  refine ⟨x, hx, deg, fun W hw hc reg => ?_⟩
  obtain ⟨_, ev⟩ := compact_landings (E := E.1) ind hc
  have ne : {z : EmbeddingReturn E.1 | z.y ∈ W}.Nonempty := by
    obtain ⟨t, ht⟩ := hw
    exact ⟨⟨t, t, RingHom.id _, rfl⟩, ht⟩
  exact frames _ ne (fun z => E.1.eval z.y) (fun a => (ev a).continuousOn)
    (fun z hz => reg z.y hz) (fun z => (s.root.shot z).P)
    (s.period_continuous ind.continuous).continuousOn

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
