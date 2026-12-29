import SectionConjecture.LogBound.CurveAnchor.Tail

/-!
# A shared logarithm for the plane and Legendre rays

This proves C2.14 of the plan on issue #2721, as stated in issue #3485. The plane time
and the Legendre coordinate use the same corrected logarithm and rational marking change.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily Matrix Filter
open scoped unitInterval Topology Matrix.Norms.Elementwise

/-- The ambient equation is e.t = w * δ with C.u * δ = 1 and δ = 1 on
the face. The logarithm for the plane time w is the one used in the
Legendre comparison and its transport on this very ray. -/
theorem Coordinate.shared_ray_log {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H} {s : D.Pt}
    {V : Panel 2 (line E).H Ix} (F : Frame V) (C : Coordinate e f)
    (a : MarkedRay U e s.toRingHom)
    (w δ : e.A) (ht : e.t = w * δ) (hu : C.u * δ = 1) (hδ : e.base δ = 1) :
    let z := C.Z a 0
    (∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt z i ∧
      Puiseux.q (z i) = a.ray.point i w ∧
      coord (f.lift (a.lift i)) = a.ray.point i w) ∧
    Tendsto z (𝓝[>] 0) high ∧
    Tendsto (fun i => z i - a.ray.z i) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (F.A.reg ∘ z) (𝓝[>] 0) (𝓝 F.A.C.val) ∧
    ∃ B : GL Ix ℚ, F.A.Changes a f (C.value a) 0 B ∧
      ∀ᶠ i in 𝓝[>] (0 : I),
        B.val.map (algebraMap ℚ ℂ) * (V.P (f.lift (a.lift i))).val =
          (1 + z i • F.A.N) * F.A.reg (z i) := by
  have htu : e.t * C.u = w := by
    calc
      e.t * C.u = w * (C.u * δ) := by rw [ht]; ring
      _ = w := by rw [hu, mul_one]
  have hu0 : e.base C.u = 1 := by
    have h := congrArg e.base hu
    simpa only [map_mul, hδ, mul_one, map_one] using h
  have hc : C.value a 0 = Complex.exp 0 := by
    rw [C.value_zero, hu0, map_one, Complex.exp_zero]
  have hx : ∀ᶠ i in 𝓝[>] (0 : I),
      coord (f.lift (a.lift i)) = a.ray.point i e.t * C.value a i := by
    filter_upwards [self_mem_nhdsWithin] with i hi
    rw [Coordinate.value, ← map_mul, a.loc i hi, RingHom.comp_apply, C.product,
      coord, f.eval_lift, RingHom.comp_apply]
  obtain ⟨hz, hhigh, hdiff⟩ := rayLog_properties a (C.value a) 0 (C.value_cont a) hc
  refine ⟨?_, hhigh, ?_, F.A.limit.comp hhigh, ?_⟩
  · filter_upwards [hz, hx] with i hi hxi
    have hp : a.ray.point i e.t * C.value a i = a.ray.point i w := by
      rw [Coordinate.value, ← map_mul, htu]
    exact ⟨hi.1, hi.2.trans hp, hxi.trans hp⟩
  · simpa only [Coordinate.Z, zero_div] using hdiff
  · exact F.A.correct a f (C.value a) 0 (covers F a f (C.value a) 0 (C.value_cont a) hc hx)

end SectionConjecture.LogBound.CurveAnchor.Legendre
