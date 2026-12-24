import SectionConjecture.LogBound.OperandTests.Endpoints
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGeometry

/-!
# Exact lengths from finite realizations

Appendix A (`eq:realucal`) and §23.8. When a realized length
is slightly too large, shorten it on the geodesic. To increase
a length we use the quadratic shift formula of [S]. The bound
also applies to a coincident pair.
-/

namespace SectionConjecture.LogBound.TargetAccuracy

noncomputable section
open OAI.NumberTheory.Transcendence.Schanuel
open CAT ShiftedLattice
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [CAT.Space X]

/-- Shorten the segment to any prescribed nonnegative length. -/
theorem shorten (x y : X) {D : ℝ} (hD : 0 ≤ D) (hd : D ≤ dist x y) :
    ∃ z, dist z y = D ∧ dist x z + D = dist x y := by
  rcases eq_or_lt_of_le hd with e | e
  · exact ⟨x, e.symm, by rw [dist_self, zero_add, e]⟩
  have hp := lt_of_le_of_lt hD e
  let t : I := ⟨D / dist x y, div_nonneg hD hp.le, (div_le_one hp).mpr hd⟩
  have ht : (t : ℝ) * dist x y = D := div_mul_cancel₀ _ hp.ne'
  refine ⟨chord y x t, ?_, ?_⟩
  · rw [dist_chord_left, dist_comm y x, ht]
  · rw [dist_comm, dist_chord_right, dist_comm y x, sub_mul, one_mul, ht, sub_add_cancel]

/-- Split a two-step bound at the given radius around the target. -/
theorem through (x y : X) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : dist x y ≤ c + r) : ∃ z, dist x z ≤ c ∧ dist z y ≤ r := by
  rcases le_total (dist x y) r with h' | h'
  · exact ⟨x, by simpa only [dist_self] using hc, h'⟩
  obtain ⟨z, hz, e⟩ := shorten x y hr h'
  exact ⟨z, le_of_add_le_add_right (e.le.trans h), hz.le⟩

/-- Choose the smaller absolute displacement of the volume coordinate. -/
theorem displacement (v : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∃ s : ℝ, 2 * s * v + s ^ 2 = q ∧ s ^ 2 ≤ q := by
  let r := Real.sqrt (v ^ 2 + q)
  have he : r ^ 2 = v ^ 2 + q := Real.sq_sqrt (by positivity)
  have hv : |v| ≤ r := Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right hq)
  rcases le_total 0 v with h | h
  · have h' := sub_nonneg.mpr ((le_abs_self v).trans hv)
    refine ⟨r - v, ?_, ?_⟩
    · linarith only [he]
    · linarith only [he, mul_nonneg h' h]
  · have h' := sub_nonpos.mpr (show -r ≤ v by simpa using neg_le_neg ((neg_le_abs v).trans hv))
    refine ⟨-r - v, ?_, ?_⟩
    · linarith only [he]
    · linarith only [he, mul_nonneg_of_nonpos_of_nonpos h' h]

variable [Lattice X] [Book X] [Priced X]

/-- Realize a fixed length D by moving only the first point.
The square of the movement is at most the absolute error in
the squared length. -/
theorem adjust (x y : X) (D : ℝ) (hD : 0 ≤ D) :
    ∃ z, dist z y = D ∧ dist x z ^ 2 ≤ |dist x y ^ 2 - D ^ 2| := by
  rcases le_total D (dist x y) with h | h
  · obtain ⟨z, hz, he⟩ := shorten x y hD h
    refine ⟨z, hz, le_trans ?_ (le_abs_self _)⟩
    rw [← he, add_sq]
    linarith only [mul_nonneg (dist_nonneg (x := x) (y := z)) hD]
  · obtain ⟨s, he, hs⟩ := displacement (vol x - vol y)
      (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg h 2))
    refine ⟨shift x s, ?_, ?_⟩
    · apply (sq_eq_sq₀ dist_nonneg hD).mp
      rw [dist_shift_sq]
      linarith only [he]
    · rw [dist_comm x, dist_shift_self, sq_abs, abs_sub_comm]
      exact hs.trans (le_abs_self _)

end
end SectionConjecture.LogBound.TargetAccuracy
