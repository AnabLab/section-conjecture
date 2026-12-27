import Mathlib.Analysis.Analytic.ChangeOrigin
import SectionConjecture.LogBound.PlaneAnchor.NodeChart

/-!
# Closed coordinate boxes for a family of nodal charts

A common positive radius works on all nearby fibres. The inverse chart
on the entire closed box stays inside any prescribed open neighbourhood
of the node in the original plane.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Metric Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The inverse chart and the normal form hold throughout the closed box
of radius r in the fibre over y. -/
structure Window (C : Chart S G) (F : Pencil S G) (y : S × G × ℂ) (r : ℝ) : Prop where
  inverse : ∀ z : ℂ × ℂ, ‖z‖ ≤ r → AnalyticAt ℂ C.xy (y, z)
  right : ∀ z : ℂ × ℂ, ‖z‖ ≤ r → C.uv (y, C.xy (y, z)) = z
  equation : ∀ z : ℂ × ℂ, ‖z‖ ≤ r →
    F.equation (y, C.xy (y, z)) = z.1 * z.2 - y.2.2 * C.h y

variable {C : Chart S G} {F : Pencil S G} {y : S × G × ℂ} {r : ℝ}

/-- Distinct points of the closed coordinate box give distinct points of the plane. -/
theorem Window.injOn (h : C.Window F y r) :
    Set.InjOn (fun z => C.xy (y, z)) (closedBall 0 r) := by
  intro z hz w hw he
  exact (h.right z (mem_closedBall_zero_iff.mp hz)).symm.trans
    ((congrArg (fun x => C.uv (y, x)) he).trans (h.right w (mem_closedBall_zero_iff.mp hw)))

/-- The inverse coordinate map is continuous up to the boundary. -/
theorem Window.continuousOn (h : C.Window F y r) :
    ContinuousOn (fun z => C.xy (y, z)) (closedBall 0 r) := by
  intro z hz
  exact ((h.inverse z (mem_closedBall_zero_iff.mp hz)).continuousAt.comp
    (f := fun w => (y, w)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

/-- The same closed box works on all nearby fibres, with image inside V. -/
theorem At.window {p : S} {a : S → ℂ × ℂ} {g : G} (h : C.At F p a g)
    {V : Set (ℂ × ℂ)} (ho : IsOpen V) (ha : a p ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)),
      C.Window F y r ∧ ∀ z : ℂ × ℂ, ‖z‖ ≤ r → C.xy (y, z) ∈ V := by
  have hv : ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ)), C.xy t ∈ V :=
    h.inverse.continuousAt.eventually (ho.eventually_mem (h.face.self_of_nhds.1.symm ▸ ha))
  obtain ⟨U, hU, W, hW, hw⟩ := mem_nhds_prod_iff.mp
    (h.inverse.eventually_analyticAt.and (h.right.and (h.equation.and hv)))
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp hW
  refine ⟨r, hr, ?_⟩
  filter_upwards [hU] with t ht
  have e (z : ℂ × ℂ) (hz : ‖z‖ ≤ r) := hw (a := (t, z)) ⟨ht, hs (mem_closedBall_zero_iff.mpr hz)⟩
  exact ⟨⟨fun z hz => (e z hz).1, fun z hz => (e z hz).2.1, fun z hz => (e z hz).2.2.1⟩,
    fun z hz => (e z hz).2.2.2⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
