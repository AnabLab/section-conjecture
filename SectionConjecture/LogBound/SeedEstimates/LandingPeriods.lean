import SectionConjecture.LogBound.SeedEstimates.LandingCompact
import SectionConjecture.LogBound.SeedEstimates.PeriodArrows

/-!
# Uniform bounds for every vertex of the ordinary diagram

Work on the given compact family. The two bounds on each leaf
propagate through the original rational arrows. No smaller family or
extra nonvanishing test is needed for the periods.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

section

variable {R P : Type} [CommRing R] [TopologicalSpace P] [Tangent.Current]
    {φ : P → R →+* ℂ} {i : FI} {Y : P → PointComparison i}
    {F : ∀ (T : Type) [Field T], (R →+* T) → ModuleFlag T⸨X⸩ i}

theorem Plan.periods_of_leaves (p : Plan φ i Y F)
    {W : Set P} (hc : IsCompact W) (h : ∀ a, ContinuousOn (fun p => φ p a) W)
    (leaf : ∀ x, PeriodBound (p.tree.input x).2.shot W) :
    p.periods W ∧ PeriodBound Y W := by
  induction p with
  | fuel _ => exact ⟨trivial, leaf ()⟩
  | plus _ _ l r =>
    obtain ⟨hl, xl⟩ := l (fun x => leaf (.inl x))
    obtain ⟨hr, xr⟩ := r (fun x => leaf (.inr x))
    exact ⟨⟨hl, hr⟩, xl.sum xr⟩
  | map _ _ eq epi ih =>
    obtain ⟨hd, src⟩ := ih leaf
    have dst := PeriodBound.image hc h eq epi src
    exact ⟨⟨hd, src, dst⟩, dst⟩
  | comap _ _ eq mono ih =>
    obtain ⟨hd, dst⟩ := ih leaf
    have src := PeriodBound.inverse_image hc h eq mono dst
    exact ⟨⟨hd, src, dst⟩, src⟩

end

variable {K : IntermediateField ℚ ℂ} {E : Desk K} [Tangent.Current]
    {i : FI} {Y : EmbeddingReturn E → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.A →+* T) → ModuleFlag T⸨X⸩ i}

theorem Plan.landing_periods (p : Plan (Plan.evaluations E) i Y F)
    (W : Set E.Mark) (hc : IsCompact W)
    (leaf : ∀ x, PeriodBound (p.tree.input x).2.shot {v | v.y ∈ W}) :
    p.periods {v | v.y ∈ W} ∧ PeriodBound Y {v | v.y ∈ W} := by
  let y : EmbeddingReturn E → E.Mark := fun v => v.y
  let : TopologicalSpace (EmbeddingReturn E) := TopologicalSpace.induced y inferInstance
  have ind : Topology.IsInducing y := ⟨rfl⟩
  obtain ⟨comp, eval⟩ := compact_landings (E := E) ind hc
  exact p.periods_of_leaves comp (fun a => (eval a).continuousOn) leaf

/-- The same orders serve both the root and the interior. The only
exclusion is the regularity test for the analytic estimates. -/
theorem Plan.uniform_landing (p : Plan (Plan.evaluations E) i Y F) (l : p.Charts) :
    ∃ x : E.A, x ≠ 0 ∧ ∃ r : p.Orders,
      ∀ W : Set E.Mark, W.Nonempty → IsCompact W → (∀ y ∈ W, E.eval y x ≠ 0) →
      (∀ a, PeriodBound (p.tree.input a).2.shot {v | v.y ∈ W}) →
      ∀ u : p.Curves, p.covered l u {v | v.y ∈ W} →
      p.estimates l r u {v | v.y ∈ W} ∧ p.periods {v | v.y ∈ W} ∧
        PeriodBound Y {v | v.y ∈ W} := by
  obtain ⟨x, hx, r, est⟩ := p.landing_estimates l
  exact ⟨x, hx, r, fun W hw comp reg leaf u h =>
    ⟨est W hw comp reg u h, p.landing_periods W comp leaf⟩⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
