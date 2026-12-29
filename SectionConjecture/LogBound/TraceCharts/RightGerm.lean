import SectionConjecture.LogBound.TraceCharts.ChartGerm
import SectionConjecture.LogBound.TraceCharts.Displacement

/-!
# Recognition of the right Taylor germ

Trperiod 981–1013. The selected right increments determine the
physical displacement in the ground chart for any continuous reading
through the origin. The size of the neighbourhood may depend on
the reading.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.Perturbation

open SAV AV Filter Topology Vertical Trace TraceRows Projection.Geometry Counterexample.Coordinates
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ] [Algebra k ℂ]
  (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
  (D : Perturbation P)

include hincl in
/-- The ground inverse recovers the right argument on the actual
geometric target. The increments need only be specified as germs. -/
theorem right_germ {Y I : Type} [TopologicalSpace Y] {y : Y} (e : I ≃ Fin P.a)
    (b : Y → D.W.R →ₐ[k] ℂ) (hb : b y = D.W.atZero ℂ)
    (hc : ∀ r, ContinuousAt (fun z => b z r) y) (Δ : Y → Space P.a)
    (hΔ : ∀ᶠ z in 𝓝 y, ∀ i, b z (D.params (e i)) = Δ z (e i)) :
    ∀ᶠ z in 𝓝 y, D.W.point (b z) = pointOver hincl (targetCart P) (D.q.ξ (Δ z)) := by
  have h (z) (hz : ∀ i, b z (D.params (e i)) = Δ z (e i)) (j : Fin P.a) :
      b z (D.params j) = Δ z j := by simpa using hz (e.symm j)
  have hzero : Δ y = 0 := by
    funext j
    rw [← h y hΔ.self_of_nhds j, hb]
    change algebraMap k ℂ (D.W.origin (D.params j)) = 0
    rw [D.centered.2, map_zero]
  have hcont : ContinuousAt Δ y := by
    apply continuousAt_pi.mpr
    intro j
    exact (hc (D.params j)).congr (hΔ.mono fun z hz => h z hz j)
  have ht : Tendsto Δ (𝓝 y) (𝓝 0) := hzero ▸ hcont.tendsto
  have hg := D.displacement_spec hincl
  have he : ∀ᶠ z in 𝓝 y, (b z).toRingHom = D.displacement hincl (Δ z) := by
    refine EtaleLift.eq_germ_of_chart D.W D.params D.centered.1 hc ?_ ?_ ?_ ?_
    · intro r
      have ha : ContinuousAt (fun z => D.displacement hincl z r) (Δ y) := by
        rw [hzero]
        exact (hg.self_of_nhds.2.1 r).continuousAt
      exact ha.comp hcont
    · rw [hb, hzero, D.displacement_zero]
      rfl
    · filter_upwards with z
      exact (b z).comp_algebraMap.trans (chartValue_comp D.W _).symm
    · filter_upwards [hΔ, ht.eventually hg] with z hz hg j
      exact (h z hz j).trans (hg.1 j).symm
  filter_upwards [ht.eventually hg, he] with z hz he
  obtain ⟨x, hx, he'⟩ := hz.2.2
  have hbx : b z = x := AlgHom.ext (RingHom.congr_fun (he.trans he'.symm))
  rw [hbx, hx]

end SectionConjecture.LogBound.TraceCharts.Perturbation
