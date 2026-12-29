import SectionConjecture.LogBound.PlaneAnchor.PlaneCylinder
import SectionConjecture.LogBound.PlaneAnchor.TurnLog

/-!
# Plane cylinders on a small turn

Fix the pointed fibre, the free coefficients and the cuts. Every sufficiently
small turn admits a continuous logarithm starting on any prescribed sheet.
Each time slice gives a cylinder in the original plane chart. The window
and strict inequality hold on the whole turn, as needed for joint continuity.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology
open scoped unitInterval

/-- A turn also stays inside any specified punctured neighbourhood, for
instance the domain on which the smooth fibres have been placed. -/
theorem eventually_turnParameter_ne {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ t : I, P (turnParameter w t) := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [eventually_turnParameter (eventually_nhdsWithin_iff.mp h)] with w hw
  intro hn t
  exact hw t (show turnParameter w t ≠ 0 from
    mul_ne_zero (show w ≠ 0 from hn) (Complex.exp_ne_zero (spin * (t : ℂ))))

namespace Chart

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A : Chart S G} {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {g : G}
    {u v : ℂ} {r : ℝ}

/-- There is always an initial sheet. In particular one may use the principal
logarithm at the starting point without imposing a branch cut on the turn. -/
theorem At.turn_start (hA : A.At F p a g) (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ L₀ : ℂ, Complex.exp L₀ = w * A.h (p, g, w) / (u * v) := by
  have hy : ContinuousAt (fun z : ℂ => (p, g, z)) 0 := by fun_prop
  have hn := hy.tendsto.eventually (hA.unit.continuousAt.eventually_ne hA.nonzero)
  filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with w hw h
  have he : w * A.h (p, g, w) / (u * v) ≠ 0 :=
    div_ne_zero (mul_ne_zero (show w ≠ 0 from hw) h) (mul_ne_zero hu₀ hv₀)
  exact ⟨_, Complex.exp_log he⟩

/-- The choice of initial sheet precedes the choice of the entire logarithm.
The same window works at all times and for all these choices. -/
theorem At.turn_cylinders (hA : A.At F p a g)
    (W : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), A.Window F y r)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ L₀ : ℂ, Complex.exp L₀ = w * A.h (p, g, w) / (u * v) →
      ∃ L : C(I, ℂ), L 0 = L₀ ∧ L 1 = L₀ + spin ∧
        (∀ t, (L t).re < 0) ∧
        (∀ t, A.Window F (p, g, turnParameter w t) r) ∧
        ∀ t, Nonempty (A.Cylinder F (p, g, turnParameter w t) u v (neck u v (L t))) := by
  let y := fun z : ℂ => (p, g, z)
  have hy : AnalyticAt ℂ y 0 := analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hH : AnalyticAt ℂ (fun z : ℂ => A.h (p, g, z)) 0 := hA.unit.comp (f := y) hy
  have hW := eventually_turnParameter (hy.continuousAt.tendsto.eventually W)
  filter_upwards [turn_log hH hA.nonzero hu₀ hv₀, hW.filter_mono nhdsWithin_le_nhds]
    with w hlog hw
  intro L₀ hL₀
  obtain ⟨L, h₀, h₁, hL⟩ := hlog L₀ hL₀
  refine ⟨L, h₀, h₁, fun t => (hL t).2, hw, fun t => ?_⟩
  exact (hw t).smooth hu hv hu₀ hv₀ (hL t).2 (hL t).1

end Chart
end SectionConjecture.LogBound.PlaneAnchor.Node
