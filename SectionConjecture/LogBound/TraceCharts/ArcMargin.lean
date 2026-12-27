import SectionConjecture.LogBound.TraceCharts.LeftPeriod
import SectionConjecture.LogBound.TraceCharts.TranslatedPeriod

/-!
# A fixed neighbourhood for the full arc path

Trperiod 981–1013 and trmean 316–323. Choose the left inverse,
the period representative and the required depth before choosing
the increments. The whole path stays in the prescribed arc region.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV Filter Topology Metric Vertical Trace TraceRows InverseChart
open Counterexample.Coordinates Projection.Geometry
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ] [Algebra k ℂ]
  (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
  (D : Perturbation P) (T : OriginChart (target P)) {σ : Type} {u : σ → T.R}
  (ν : Parameters T.origin u)

/-- One fixed depth suffices for all ordinary paths at the given
embedding. The chosen left point works over the whole disk. -/
theorem arc_period_margin {C : Set (Space P.a)} (hC : C ∈ 𝓝 0) :
    ∃ (L : (ν.J → ℂ) → T.R →ₐ[k] ℂ) (l : (ν.J → ℂ) → Space P.a) (R : ℝ),
      L 0 = T.atZero ℂ ∧ l 0 = 0 ∧
      ∀ {U : Set ℂ} (d : ℂ → ν.J → ℂ) (Δ : ℂ → Space P.a),
        DifferentiableOn ℂ d U → DifferentiableOn ℂ Δ U →
        (∀ z ∈ U, ‖d z‖ ≤ Real.exp (-R)) → (∀ z ∈ U, ‖Δ z‖ ≤ Real.exp (-R)) →
        let path := fun z => l (d z) + D.q.κ (Δ z)
        DifferentiableOn ℂ path U ∧ Set.MapsTo path U C ∧
        ∀ z ∈ U, (∀ i, L (d z) (u (ν.index i)) =
          algebraMap k ℂ (T.origin (u (ν.index i))) + d z i) ∧
          (∀ r, AnalyticAt ℂ (fun w => L w r) (d z)) ∧
          pointAt hincl (targetCart P) D.q.lie (l (d z)) = T.point (L (d z)) := by
  obtain ⟨L, l, hL, hl, h⟩ := exists_left_period hincl D T ν
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hC
  have ht : Tendsto l (𝓝 0) (𝓝 0) := hl ▸ h.self_of_nhds.2.2.1.continuousAt.tendsto
  have ht' : Tendsto D.q.κ (𝓝 0) (𝓝 0) :=
    by simpa only [D.q.center] using D.q.analytic_κ.continuousAt.tendsto
  obtain ⟨b, hb, hdiff⟩ := differentiableOn_add_κ D.q
  obtain ⟨r, hr, h₁⟩ := Metric.mem_nhds_iff.mp
    (h.and (ht.eventually (ball_mem_nhds (0 : Space P.a) (half_pos hε))))
  obtain ⟨s, hs, h₂⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : Space P.a) hb)
      (ht' (ball_mem_nhds (0 : Space P.a) (half_pos hε))))
  obtain ⟨R, hR⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (lt_min hr hs))).exists
  obtain ⟨hRr, hRs⟩ := lt_min_iff.mp hR
  refine ⟨L, l, R, hL, hl, ?_⟩
  intro U d Δ hd hΔ hdx hΔx path
  have h₃ (z) (hz : z ∈ U) := h₁ (mem_ball_zero_iff.mpr ((hdx z hz).trans_lt hRr))
  have h₄ (z) (hz : z ∈ U) := h₂ (mem_ball_zero_iff.mpr ((hΔx z hz).trans_lt hRs))
  refine ⟨hdiff (l := l ∘ d) (fun z hz =>
    (h₃ z hz).1.2.2.1.differentiableAt.comp_differentiableWithinAt z (hd z hz)) hΔ
    (fun z hz => mem_ball_zero_iff.mp (h₄ z hz).1), ?_, ?_⟩
  · intro z hz
    refine he (mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt ?_))
    exact (add_lt_add (mem_ball_zero_iff.mp (h₃ z hz).2)
      (mem_ball_zero_iff.mp (h₄ z hz).2)).trans_eq (add_halves _)
  · exact fun z hz => ⟨(h₃ z hz).1.1, (h₃ z hz).1.2.1, (h₃ z hz).1.2.2.2⟩

end SectionConjecture.LogBound.TraceCharts
