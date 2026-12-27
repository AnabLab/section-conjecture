import SectionConjecture.LogBound.SeedEstimates.ActiveAssembly
import SectionConjecture.LogBound.SeedEstimates.DormantRange
import SectionConjecture.LogBound.SeedEstimates.ExhibitedWindow
import SectionConjecture.LogBound.SeedEstimates.LandingPeriods
import SectionConjecture.LogBound.SeedEstimates.LeafPeriods
import SectionConjecture.LogBound.SeedEstimates.LivePlan

/-!
# One window for the active and dormant sides of the ordinary source

For #2721 and #3672, trperiod 1148–1155 and trmark 7–31. Select the
orders, the regularity test and the dormant range before the set of
marks. The same occurrence charts and curves give both the reading
on the displaced inputs and the source at specialization.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree
open FlagInterpolation (push)

universe z v

variable [Tangent.Current] [HodgeMetric.Rules]
    {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}

/-- Keep the two readings on the same compact landing. The orders, the
numbered basis, the degrees and the nonvanishing test are all
chosen before the curves. -/
theorem LivePlan.landing_source (s : LivePlan (admissible d B.selection) E)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (b : GL s.root.n.α ℂ) :
    ∃ (l : s.plan.Charts) (r : s.plan.Orders) (x : E.1.A), x ≠ 0 ∧
      ∃ (n m : ℕ) (e : Fin m ≃ s.root.n.α) (k : Fin m → ℤ),
      ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
        ∃ (u : s.plan.Curves) (ρ : ℝ), 0 < ρ ∧
          s.plan.covered l u {v | v.y ∈ W} ∧
          s.plan.estimates l r u {v | v.y ∈ W} ∧
          s.plan.periods {v | v.y ∈ W} ∧
          (∀ i (p : EmbeddingReturn E.1), p.y ∈ W → ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
            s.plan.fuelRead l u i p z =
              ⟨(s.plan.tree.input i).2.n, (Requests.at_code.{z,v} (B := B) s.plan s.allowed i).2.walk p z⟩) ∧
          ∃ w : (s.table π onto).Window s.plan, (∃ hm : w.m = m,
            w.order = (finCongr hm).trans e ∧ w.deg = k ∘ finCongr hm) ∧
            w.W = {v | v.y ∈ W} ∧ w.b = b ∧ w.N = n ∧ w.Specializes ∧ w.SourceGoal ∧
            ∀ p ∈ w.W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < w.r →
              s.plan.read l u p z = push (MatrixApprox.basisMap ℂ w.order) (w.F p z) := by
  let y := fun p : EmbeddingReturn E.1 => p.y
  let : TopologicalSpace (EmbeddingReturn E.1) := TopologicalSpace.induced y inferInstance
  have ind : Topology.IsInducing y := ⟨rfl⟩
  obtain ⟨l, charts⟩ := Requests.walk_charts.{z,v} (B := B) s.plan s.allowed
  obtain ⟨n, fits⟩ := Requests.dormant_range (B := B) s.plan s.allowed
  obtain ⟨x, hx, r, bound⟩ := s.plan.uniform_landing l
  obtain ⟨a, ha, m, e, k, source⟩ :=
    Plan.exhibited_window (D := s.table π onto) s.plan l b n
  refine ⟨l, r, x * a, mul_ne_zero hx ha, n, m, e, k, ?_⟩
  intro W hw hc reg
  have both (t) (ht : t ∈ W) : E.1.eval t x ≠ 0 ∧ E.1.eval t a ≠ 0 := by
    simpa only [map_mul, ne_eq, mul_eq_zero, not_or] using reg t ht
  obtain ⟨u, ρ, pos, cover, read⟩ := charts W hc
  obtain ⟨est, all, root⟩ := bound W hw hc (fun t ht => (both t ht).1)
    (Requests.period_bounds (B := B) s.plan s.allowed W hc) u cover
  obtain ⟨comp, ev⟩ := compact_landings (E := E.1) ind hc
  have hw' : (y ⁻¹' W).Nonempty := by
    obtain ⟨t, ht⟩ := hw
    exact ⟨⟨t, t, RingHom.id _, rfl⟩, ht⟩
  obtain ⟨w, he, hW, hb, hn, hs, hsrc, hF, hread⟩ :=
    source _ hw' comp (fun a => (ev a).continuousOn) (fun p hp => (both p.y hp).2) u cover
      root (fun v _ => fits v)
  refine ⟨u, ρ, pos, cover, est, all, read, w, he, hW, hb, hn, hs, hsrc, ?_⟩
  intro p hp z hz hr
  rw [hW] at hp
  rw [hF]
  exact hread p hp z hz hr

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
