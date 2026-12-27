import SectionConjecture.LogBound.TraceCharts.MovingWindow
import SectionConjecture.LogBound.TraceCharts.MovingDisc

/-!
# Joint holomorphy of the room base on moving slices

Trmark 437–466. Restrict the graph arguments to one neighbourhood
of the starting point. The angular and graph variables can then
vary simultaneously, with the same bounds for the two displacements
as on a single slice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.RoomMarks

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial Filter Metric EtaleLift
open Real (exp)
open scoped Topology

variable {κ J T R : Type} [Fintype κ] [CommRing T] [CommRing R]
  [Algebra R[X] T] [Algebra.Etale R[X] T] {D : PuncturedLineData T} {c : J → T}
  {G : Type} [Group G] {F : Torsor D.B G} {e : ℕ+} {j : J} (r : Room (c j) F e)
  {x : (κ → ℂ) → R →+* ℂ} {b : (κ → ℂ) → ℂ → T →+* ℂ}
  {z₀ : κ → ℂ} {A L : ℝ}

/-- The graph neighbourhood is chosen before the holomorphic
parametrization, the angles and the larger room disk. -/
theorem joint_base (ev : T →+* R)
    (hx : ∀ᶠ z in 𝓝 z₀, ∀ a, AnalyticAt ℂ (fun z => x z a) z)
    (hb : ∀ᶠ z in 𝓝 z₀, b z 0 = (x z).comp ev ∧
      ∀ s : ℂ, ‖s‖ < exp (-A * (1 + L)) →
        (∀ a, b z s (algebraMap R[X] T a) = eval₂ (x z) s a) ∧
        (∀ t, AnalyticAt ℂ (fun s => b z s t) s) ∧ VertexBounds c D.holes A L (b z s)) :
    ∃ U ∈ 𝓝 z₀, ∀ {Λ : Type} [Fintype Λ] {v : Λ → ℂ} {ρ : ℝ}
      {y : (Λ → ℂ) → κ → ℂ} {s t : (Λ → ℂ) → ℂ},
      Set.MapsTo y (ball v ρ) U → AnalyticOnNhd ℂ y (ball v ρ) →
      AnalyticOnNhd ℂ s (ball v ρ) → AnalyticOnNhd ℂ t (ball v ρ) →
      (∀ z ∈ ball v ρ, ‖s z‖ < exp (-A * (1 + L))) →
      (∀ z ∈ ball v ρ, ‖t z‖ ^ e.val ≤ exp (-A * (1 + L))) →
      ∀ p₀ : r.D →+* ℂ,
      let a := fun z => b (y z) (s z)
      (∀ z ∈ ball v ρ, (shade D (c j) e).eval₂ (a z) (t z) ≠ 0) ∧
      ∀ f, AnalyticOnNhd ℂ (fun z => baseFamily r a t p₀ z f) (ball v ρ) := by
  refine ⟨_, eventually_eventually_nhds.mpr (hx.and hb), ?_⟩
  intro Λ _ v ρ y s t hy hy' hs ht hs' ht' p₀ a
  have hyz (z) (hz : z ∈ ball v ρ) :
      ∀ᶠ w in 𝓝 (y z), (∀ r, AnalyticAt ℂ (fun w => x w r) w) ∧
        b w 0 = (x w).comp ev ∧
        ∀ s : ℂ, ‖s‖ < exp (-A * (1 + L)) →
          (∀ a, b w s (algebraMap R[X] T a) = eval₂ (x w) s a) ∧
          (∀ t, AnalyticAt ℂ (fun s => b w s t) s) ∧ VertexBounds c D.holes A L (b w s) :=
    hy hz
  have hshade (z) (hz : z ∈ ball v ρ) :=
    ((hyz z hz).self_of_nhds.2.2 (s z) (hs' z hz)).2.2.shade_ne j (ht' z hz)
  refine ⟨hshade, fun f z hz => analyticAt_baseFamily r p₀ ?_ (ht z hz) (hshade z hz) f⟩
  have hdisc := MovingDisc.eventually_analyticAt_of_section (x := x) (b := b) ev
    ((hyz z hz).mono fun _ h => h.1)
    ((hyz z hz).mono fun _ h t s hs =>
      (h.2.2 s (by simpa using hs)).2.1 t |>.continuousAt.continuousWithinAt)
    ((hyz z hz).mono fun _ h s hs => (h.2.2 s (by simpa using hs)).1)
    ((hyz z hz).mono fun _ h => h.2.1)
    (show s z ∈ ball (0 : ℂ) (exp (-A * (1 + L))) by simpa using hs' z hz)
  have hp : AnalyticAt ℂ (fun z => extend (y z) (s z)) z := by
    refine analyticAt_pi_iff.mpr ?_
    rintro (_ | i)
    · exact hs z hz
    · exact analyticAt_pi_iff.mp (hy' z hz) i
  exact fun g => (hdisc.self_of_nhds g).comp (f := fun z => extend (y z) (s z)) hp

end SectionConjecture.LogBound.TraceCharts.RoomMarks
