import SectionConjecture.LogBound.CurveAnchor.Bridge

/-!
# Bridges from a common strip

A strip of ambient points and logarithms over a path in the face joins two marked rays near
the face. Every sufficiently short pair of cuts is then connected by a
`CurveAnchor.Bridge`: rescale the height `j` to `r * j`, and store the logarithms of the
two rays at height zero. This is a step of C2.14 of the plan on issue #2721; it links the
interpolation on a strip to the transport tests in `CurveAnchor/Bridge.lean`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Filter
open scoped Topology unitInterval

/-- Rescale the same interpolating rectangle to every sufficiently short pair
of cuts. Only positive heights prescribe the logarithm, so the statement also
applies when the second ray is a prescribed turn of the first. -/
theorem bridge_of_strip {D U : Hall} {e : Edge D.A U.A} {x y : D.Pt}
    (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)
    (p : Path x y) (l : I × I → (e.A →+* ℂ)) (z : I × I → ℂ)
    {ε : I} (hε : 0 < ε)
    (hl : ContinuousOn l {v | v.2 < ε})
    (hz : ContinuousOn z {v | 0 < v.2 ∧ v.2 < ε})
    (bottom : ∀ i, l (i, 0) = (p i).toRingHom.comp e.base)
    (ends : ∀ j, 0 < j → j < ε →
      l (0, j) = a.ray.point j ∧ l (1, j) = b.ray.point j ∧
      z (0, j) = a.ray.z j ∧ z (1, j) = b.ray.z j)
    (exp : ∀ i j, 0 < j → j < ε → Puiseux.q (z (i, j)) = l (i, j) e.t) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r, ∃ m : I → Ray e.A,
      Bridge e p m ∧ m 0 = (cut a r hr).ray ∧ m 1 = (cut b r hr).ray ∧
      ∀ i, (m i).point 1 = l (i, r) := by
  filter_upwards [Ioo_mem_nhdsGT hε] with r hrε hr
  have low (j : I) : r * j < ε := unitInterval.mul_le_left.trans_lt hrε.2
  have h0 : l (0, 0) = a.ray.point 0 := by rw [bottom, p.source, a.runs.start]
  have h1 : l (1, 0) = b.ray.point 0 := by rw [bottom, p.target, b.runs.start]
  have scale : Continuous fun v : I × I => (v.1, r * v.2) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  refine ⟨fun i => ⟨fun j => l (i, r * j), fun j =>
    if j = 0 then (if i = 0 then a.ray.z 0 else b.ray.z 0) else z (i, r * j)⟩,
    ⟨fun i => ?_, ?_, ?_, fun i j hj => ?_⟩, ?_, ?_, fun i => ?_⟩
  · simpa using bottom i
  · exact hl.comp_continuous scale fun v => low v.2
  · refine (hz.comp scale.continuousOn fun v hv => ⟨mul_pos hr hv, low v.2⟩).congr ?_
    exact fun v hv => ite_eq_right (ne_of_gt hv)
  · simpa only [ite_eq_right hj.ne'] using exp i (r * j) (mul_pos hr hj) (low j)
  · refine congrArg₂ Ray.mk (funext fun j => ?_) (funext fun j => ?_) <;>
      rcases eq_or_ne j 0 with rfl | hj
    · simpa using h0
    · exact (ends _ (mul_pos hr (unitInterval.pos_iff_ne_zero.mpr hj)) (low j)).1
    · simp
    · simpa [hj] using
        (ends _ (mul_pos hr (unitInterval.pos_iff_ne_zero.mpr hj)) (low j)).2.2.1
  · refine congrArg₂ Ray.mk (funext fun j => ?_) (funext fun j => ?_) <;>
      rcases eq_or_ne j 0 with rfl | hj
    · simpa using h1
    · exact (ends _ (mul_pos hr (unitInterval.pos_iff_ne_zero.mpr hj)) (low j)).2.1
    · simp
    · simpa [hj] using
        (ends _ (mul_pos hr (unitInterval.pos_iff_ne_zero.mpr hj)) (low j)).2.2.2
  · simp

end SectionConjecture.LogBound.CurveAnchor
