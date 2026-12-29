import SectionConjecture.LogBound.PlaneAnchor.StripTurns
import SectionConjecture.LogBound.CurveAnchor.Segment

/-!
# Moving two marked rays over a face path

Keep the multiplier as an extra coordinate. The time interpolates the
stored logarithms of the actual rays, so both cuts have the specified
branches. One short interval works for the strip and all its rotations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor Filter Set Topology
open scoped unitInterval

variable {D H : Hall} {e : Edge D.A H.A} {s t : D.Pt}

private theorem lift_log (a : MarkedRay H e s.toRingHom) :
    ContinuousOn a.ray.z (Ioi 0) ∧ Tendsto (stripQ ∘ a.ray.z) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨a.runs.arg.mono (fun i hi => ray_ne a hi), (ray_zero a).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with i hi
  exact (a.runs.exp i (ray_ne a hi)).symm

/-- The strip time specializes to the actual edge parameters. -/
theorem strip_ends (a : MarkedRay H e s.toRingHom) (b : MarkedRay H e t.toRingHom)
    (j : I) : stripTime a.ray.z b.ray.z (0, j) = a.ray.point j e.t ∧
      stripTime a.ray.z b.ray.z (1, j) = b.ray.point j e.t := by
  by_cases hj : j = 0
  · simp only [hj, stripTime, ite_true, a.runs.start, b.runs.start, RingHom.comp_apply,
      e.zero, map_zero, and_self]
  have pos : 0 < j := lt_of_le_of_ne bot_le (Ne.symm hj)
  simp only [stripTime, ite_eq_right hj]
  change Puiseux.q (blend 0 _ _) = _ ∧ Puiseux.q (blend 1 _ _) = _
  rw [blend_zero, blend_one]
  exact ⟨a.runs.exp _ (ray_ne a pos), b.runs.exp _ (ray_ne b pos)⟩

/-- The face coordinates can all change. The projected path on the
boundary is homotopic to the prescribed path relative to its ends. -/
theorem face_motion (x y : C(I, D.Pt)) (p : Path (x 0) (y 0))
    (a : MarkedRay H e (x 0).toRingHom) (b : MarkedRay H e (y 0).toRingHom)
    (δ : e.A) (hδ : e.base δ = 1)
    (U : Set ((D.Pt × ℂ) × ℂ)) (ho : IsOpen U) (h : ∀ i, ((p i, 1), 0) ∈ U) :
    Continuous (stripTime a.ray.z b.ray.z) ∧
    ∃ (q : Path (x 0) (y 0)) (u : C(I × I, D.Pt × ℂ)), p.Homotopic q ∧
      (∀ i, u (i, 0) = (q i, 1)) ∧
      (∀ t, u (0, t) = (x t, a.ray.point t δ)) ∧
      (∀ t, u (1, t) = (y t, b.ray.point t δ)) ∧
      ∀ᶠ t in 𝓝 (0 : I), ∀ i, ∀ r : I,
        (u (i, t), stripTime a.ray.z b.ray.z (i, t) * Puiseux.q (r : ℝ)) ∈ U := by
  let A : C(I, D.Pt × ℂ) :=
    ⟨fun t => (x t, a.ray.point t δ), x.continuous.prodMk (continuous_points.mp a.runs.cont δ)⟩
  let B : C(I, D.Pt × ℂ) :=
    ⟨fun t => (y t, b.ray.point t δ), y.continuous.prodMk (continuous_points.mp b.runs.cont δ)⟩
  let P : Path (A 0) (B 0) := ⟨⟨fun i => (p i, 1), p.continuous.prodMk continuous_const⟩,
    by simp [A, a.runs.start, hδ], by simp [B, b.runs.start, hδ]⟩
  obtain ⟨ht, Q, u, hom, sub, hz, ha, hb, hw⟩ :=
    uniform_turn_strip A B P U ho h _ _ (lift_log a).1 (lift_log b).1 (lift_log a).2 (lift_log b).2
  let π : C(D.Pt × ℂ, D.Pt) := ⟨Prod.fst, continuous_fst⟩
  refine ⟨ht, Q.map π.continuous, u, hom.map π, ?_, ha, hb, hw⟩
  intro i
  obtain ⟨j, hj⟩ := sub (mem_range_self i)
  rw [hz]
  change Q i = ((Q i).1, 1)
  rw [← hj]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.Transport
