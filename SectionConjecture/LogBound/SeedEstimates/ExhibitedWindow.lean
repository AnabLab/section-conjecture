import SectionConjecture.LogBound.SeedEstimates.PlanWindow
import SectionConjecture.LogBound.SeedEstimates.WindowSource

/-!
# A window for the ordinary source of an exhibited plan

For M3 the principal open, ordering and degrees are chosen once for the plan.
The calculated Laurent specialization then identifies the moving tape in the
same numbered frame on every compact family in that open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push std Fits)
open Filter Topology

variable {R P ι : Type} [CommRing R] [IsDomain R] [Tangent.Current]
    [Nonempty P] [TopologicalSpace P] [Finite ι] {D : Bare R P ι}

/-- The fixed numbering and degrees work for every window of the given chart.
The source comparison uses the root specialization of the plan itself. -/
theorem Plan.exhibited_window (d : Plan D.φ D.root.n D.root.shot D.root.flag)
    (l : d.Charts) (b : GL D.root.n ℂ) (N : ℕ) :
    ∃ x : R, x ≠ 0 ∧ ∃ (m : ℕ) (e : Fin m ≃ D.root.n.α) (k : Fin m → ℤ),
      ∀ (W : Set P), W.Nonempty → IsCompact W →
        (∀ a, ContinuousOn (fun p => D.φ p a) W) → (∀ p ∈ W, D.φ p x ≠ 0) →
        ∀ u : d.Curves, d.covered l u W →
        (∃ C : ℝ, ∀ p ∈ W, ∀ i j,
          ‖(D.root.shot p).P.val i j‖ ≤ C ∧ ‖(D.root.shot p).P⁻¹.val i j‖ ≤ C) →
        (∀ p ∈ W, Fits N (D.root.shot p).M.F) →
        ∃ w : D.Window d, (∃ hm : w.m = m,
          w.order = (finCongr hm).trans e ∧ w.deg = k ∘ finCongr hm) ∧
          w.W = W ∧ w.b = b ∧ w.N = N ∧ w.Specializes ∧ w.SourceGoal ∧
          (∀ p z, w.F p z = push (w.Ψ p z) (std w.deg)) ∧
          ∀ p ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < w.r →
            d.read l u p z = push (basisMap ℂ w.order) (push (w.Ψ p z) (std w.deg)) := by
  obtain ⟨x, hx, m, e, k, h⟩ := d.window l
  refine ⟨x, hx, m, e, k, ?_⟩
  intro W hw hW hc hn u hu hB hN
  obtain ⟨r, C, Ψ, hr, hC, hb, hg⟩ := h W hw hW hc hn u hu hB
  let w : D.Window d := {
    m := m
    order := e
    b := b
    W := W
    deg := k
    r := r
    C := C
    hr := hr
    hC := hC.le
    F := fun p z => push (Ψ p z) (std k)
    Ψ := Ψ
    bounds := hb
    shows := fun p hp z _ hz => ⟨(hb p hp z hz).2.1, rfl⟩
    branch := by
      intro p hp
      refine ⟨d.read l u p, (hg p hp).1, ?_⟩
      have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) r :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr)
      filter_upwards [hball, self_mem_nhdsWithin] with z hz hz₀
      exact (hg p hp).2.1 z hz₀ (by simpa using hz)
    N := N
    hodge := hN }
  have hs : w.Specializes := fun p hp => (hg p hp).2.2
  have hsrc : w.SourceGoal := fun _ => ⟨w.makeSource, hs, fun _ _ hm q => w.ordinary hs hm q⟩
  exact ⟨w, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, hs, hsrc, fun _ _ => rfl,
    fun p hp => (hg p hp).2.1⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
