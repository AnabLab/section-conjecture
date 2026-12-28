import SectionConjecture.LogBound.SeedEstimates.PlanMinors
import SectionConjecture.LogBound.SeedEstimates.OrdinaryTensor

/-!
# A single regularity test before choosing the landing window

Give the full set of returns the topology induced by the landing.
All ring evaluations are continuous for this topology. Compactness
then passes to the entire inverse image of the marked window, without
a choice of source, sector or arithmetic automorphism.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

variable {K : IntermediateField ℚ ℂ} {E : Desk K} [Tangent.Current]
    {i : FI} {Y : EmbeddingReturn E → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.A →+* T) → ModuleFlag T⸨X⸩ i}

omit [Tangent.Current] in
theorem compact_landings [TopologicalSpace (EmbeddingReturn E)]
    (ind : Topology.IsInducing (fun v : EmbeddingReturn E => v.y))
    {W : Set E.Mark} (hc : IsCompact W) :
    IsCompact {v : EmbeddingReturn E | v.y ∈ W} ∧
    (∀ a : E.A, Continuous (fun v : EmbeddingReturn E => E.eval v.y a)) := by
  let y : EmbeddingReturn E → E.Mark := fun v => v.y
  have onto : Function.Surjective y := fun t => ⟨⟨t, t, RingHom.id _, rfl⟩, rfl⟩
  have comp : IsCompact (y ⁻¹' W) := ind.isCompact_iff.mpr (by
    change IsCompact (y '' (y ⁻¹' W))
    rw [Set.image_preimage_eq W onto]
    exact hc)
  exact ⟨comp, fun a =>
    (Sol.continuous_apply a).comp (E.loc.continuous.comp ind.continuous)⟩

theorem Plan.landing_estimates (p : Plan (Plan.evaluations E) i Y F) (l : p.Charts) :
    ∃ x : E.A, x ≠ 0 ∧ ∃ r : p.Orders,
      ∀ W : Set E.Mark, W.Nonempty → IsCompact W → (∀ y ∈ W, E.eval y x ≠ 0) →
      ∀ u : p.Curves, p.covered l u {v | v.y ∈ W} → p.estimates l r u {v | v.y ∈ W} := by
  let y : EmbeddingReturn E → E.Mark := fun v => v.y
  let : TopologicalSpace (EmbeddingReturn E) := TopologicalSpace.induced y inferInstance
  have ind : Topology.IsInducing y := ⟨rfl⟩
  obtain ⟨x, hx, r, est⟩ := p.all_estimates l
  refine ⟨x, hx, r, ?_⟩
  intro W hw comp reg
  obtain ⟨hc, eval⟩ := compact_landings (E := E) ind comp
  have hv : (y ⁻¹' W).Nonempty := by
    obtain ⟨t, ht⟩ := hw
    exact ⟨⟨t, t, RingHom.id _, rfl⟩, ht⟩
  exact est (y ⁻¹' W) hv hc (fun a => (eval a).continuousOn) (fun v hv => reg _ hv)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
